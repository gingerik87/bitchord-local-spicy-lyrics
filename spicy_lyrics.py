"""Prende i testi word-by-word dall'archivio di Spicy Lyrics e li scrive nei tag.

Spicy Lyrics (l'estensione di Spotify) non salva niente in locale: interroga un
archivio di sync fatti dalla community, lo stesso che ora risponde su

    GET https://api.spicylyrics.org/v1/lyrics/{id}

dove `Type: "Syllable"` vuol dire tempi per parola (o per pezzo di parola).
Questo script usa quella risposta al posto di uno sync fatto a mano: cerca il
brano per titolo/artista/durata (la ricerca interna risolve l'id Spotify, non
serve un account Spotify) e scrive nei tag esattamente quello che scrive
BitChord quando scarica un brano.

Dove scrive, e perche' li' (i campi sono quelli di Mp4Tagger/FlacTagger/
WebmTagger, letti da EmbeddedLyrics):

  M4A/MP4   ©lyr       LRC a righe, il campo standard che leggono tutti i player
            ----:com.music.bitchord:BITCHORD_LYRICS
                         forma A2 con i tempi di ogni parola; un altro player
                         ignora l'item per intero, quindi ©lyr resta pulito
  FLAC      LYRICS     LRC a righe
            BITCHORD_LYRICS   forma A2
  WEBM      LYRICS / BITCHORD_LYRICS   gli stessi due, come commenti

Un `.lrc` affiancato non serve: BitChord lo legge solo accanto a una playlist
`.m3u8` (i pacchetti offline), non accanto a un `.m4a`. E gli MP3 non hanno un
campo per l'A2, quindi restano fuori: per il word-by-word servono m4a/flac/webm.

Forma A2, la stessa di LrcWriter.toEnhancedLrc e di embed_lyrics.py:
`[mm:ss.xx]<mm:ss.xx>parola …<mm:ss.xx>` con lo stamp finale vuoto che da' una
durata all'ultima parola. Il lead va in ordine crescente; il coro va in coda fra
parentesi e tiene i SUOI tempi, anche quando partono prima dell'ultima parola
del lead — e' cosi' che BitChord lo stacca e lo illumina a parte.

Prima di scrivere, ogni riga A2 passa per le regex e la logica di
LrcLib.parseLrc (validate() di embed_lyrics.py). Dopo, lo script rilegge i tag e
verifica che siano quelli scritti, che gli altri tag non siano cambiati e che la
durata sia la stessa. La prima volta che tocca un file ne salva i tag in
`spicy-tag-restore.json`, cosi' si puo' tornare indietro.

Serve una chiave gratuita: https://developers.spicylyrics.org/dashboard/applications
Crea un'applicazione, copia la chiave `sl_sk_...` (viene mostrata una volta sola)
e incollala in `spicy.key` accanto a questo script, oppure mettila in
SPICY_LYRICS_SECRET_KEY. Non va in chat e non va committata.

Uso:
  python spicy_lyrics.py <file-o-cartella> [<file-o-cartella> ...]
                         [--dry] [--force] [--offset SECONDI]

  --dry      mostra corrispondenza, righe e A2 senza scrivere niente
  --force    riscarica e riscrive anche un file che ha gia' i tempi di parola
  --offset   sposta tutti i tempi (secondi, anche negativi), come in embed_lyrics

Esempi:
  python spicy_lyrics.py "C:/Users/Ginge/Music/ita/Thasupreme (sistemati)" --dry
  python spicy_lyrics.py "C:/Users/Ginge/Music/ita/Thasupreme (sistemati)"
"""

import json
import os
import re
import sys
import time
import unicodedata
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

from mutagen import File as MediaFile
from mutagen.mp4 import MP4FreeForm

from embed_lyrics import stamp, validate

API = "https://api.spicylyrics.org"
HERE = Path(__file__).resolve().parent
KEY_FILE = HERE / "spicy.key"
CACHE_FILE = HERE / "spicy-cache.json"
RESTORE_FILE = HERE / "spicy-tag-restore.json"
AUDIO = {".m4a", ".mp4", ".m4b", ".flac", ".webm", ".weba"}
WORD_STAMP = re.compile(r"<\d{1,3}:\d{2}[.:]\d{2,3}>")
LEET = str.maketrans({"3": "e", "$": "s", "4": "a", "@": "a", "0": "o", "1": "i"})
MEAN = "com.music.bitchord"
WORD_FIELD = "BITCHORD_LYRICS"


# ------------------------------------------------------------------- chiave

def api_key():
    value = os.environ.get("SPICY_LYRICS_SECRET_KEY", "").strip()
    if value:
        return value
    if KEY_FILE.exists():
        for line in KEY_FILE.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                return line.split()[0]
    return ""


# ---------------------------------------------------------------------- rete

def api_get(path, params, key):
    """(stato, corpo). stato 0 = rete; corpo {"error": ...} quando c'e' un errore."""
    url = API + path
    if params:
        url += "?" + urlencode(params)
    request = Request(url, headers={
        "Authorization": f"Bearer {key}",
        "Accept": "application/json",
        "User-Agent": "BitChord local lyrics",
    })
    try:
        with urlopen(request, timeout=20) as response:
            return response.status, json.loads(response.read().decode("utf-8"))
    except HTTPError as error:
        body = None
        try:
            body = json.loads(error.read().decode("utf-8"))
        except Exception:
            pass
        code = ((body or {}).get("Body") or {}).get("error") or f"http_{error.code}"
        return error.code, {"error": code}
    except (URLError, TimeoutError, OSError) as error:
        return 0, {"error": f"rete: {error}"}


# ----------------------------------------------------------------- matching

def norm(text):
    text = unicodedata.normalize("NFKD", str(text or ""))
    text = "".join(c for c in text if not unicodedata.combining(c))
    text = text.lower().translate(LEET).replace("’", "'").replace("'", "")
    text = re.sub(r"\((?:feat|ft|con|prod|official|video|lyrics|testo|remix|remaster|"
                  r"edit|deluxe|bonus|live|acoustic)[^)]*\)", " ", text)
    text = re.sub(r"\[[^]]*]", " ", text)
    return re.sub(r"[^a-z0-9]+", " ", text).strip()


def pick_result(results, title, artist, duration):
    """La versione giusta: la durata distingue remix e registrazioni diverse."""
    wanted, wanted_artist = norm(title), norm(artist)
    tolerance = max(3.0, duration * 0.02) if duration else 0.0
    scored = []
    for result in results or []:
        length = float(result.get("duration") or 0)
        delta = abs(length - duration) if duration and length else 0.0
        title_match = bool(wanted) and norm(result.get("title")) == wanted
        names = [norm(name) for name in (result.get("artists") or []) if norm(name)]
        artist_hit = any(name == wanted_artist or wanted_artist in name or name in wanted_artist
                         for name in names) if wanted_artist else False
        scored.append((result, delta, title_match, artist_hit))
    close = [entry for entry in scored if entry[1] <= tolerance]
    close.sort(key=lambda entry: (not entry[2], not entry[3], entry[1]))
    if close:
        return close[0][0]
    for result, _, title_match, artist_hit in scored:
        if title_match and artist_hit and result.get("tier") == "exact":
            return result
    return None


# ------------------------------------------------------------- conversione

def ms(value):
    try:
        seconds = float(value)
    except (TypeError, ValueError):
        return 0
    return round(seconds * 1000) if seconds > 0 else 0


def words_of(group):
    """Sillabe -> parole: `IsPartOfWord` dice che la prossima continua la parola."""
    words, current = [], None
    for item in (group or {}).get("Syllables") or []:
        text = str(item.get("Text") or "").strip()
        if not text:
            continue
        start, end = ms(item.get("StartTime")), ms(item.get("EndTime"))
        end = max(end, start)
        if current is not None and current["joins"]:
            current["text"] += text
            current["end"] = max(current["end"], end)
        else:
            current = {"start": start, "end": end, "text": text, "joins": False}
            words.append(current)
        current["joins"] = bool(item.get("IsPartOfWord"))
    return words


def build(body, offset_ms=0):
    """Risposta Syllable -> (righe LRC a righe, righe A2, gruppi di coro)."""
    plain, a2, groups = [], [], []
    for item in body.get("Content") or []:
        if item.get("Type") not in (None, "Vocal"):
            continue
        lead = words_of(item.get("Lead"))
        backing = []
        for group in item.get("Background") or []:
            backing += words_of(group)
        if not lead and not backing:
            continue

        starts = [word["start"] for word in (lead or backing) if word["start"]]
        line_ms = (min(starts) if starts else ms(item.get("StartTime"))) + offset_ms

        text = " ".join(word["text"] for word in lead)
        shown = text
        if backing:
            group_text = " ".join(word["text"] for word in backing)
            groups.append(group_text)
            shown = f"{text} ({group_text})".strip()
        plain.append(f"[{stamp(line_ms)}]{shown}")

        parts, previous = [], line_ms
        for word in lead:
            start = max(word["start"] + offset_ms, previous)
            previous = start
            parts.append((start, word["text"], max(word["end"] + offset_ms, start)))
        for index, word in enumerate(backing):
            piece = word["text"]
            if index == 0:
                piece = "(" + piece
            if index == len(backing) - 1:
                piece = piece + ")"
            start = word["start"] + offset_ms
            parts.append((start, piece, max(word["end"] + offset_ms, start)))
        if not parts:
            continue
        close = max(max(part[2] for part in parts), parts[-1][0])
        body_line = " ".join(f"<{stamp(start)}>{piece}" for start, piece, _ in parts)
        a2.append(f"[{stamp(line_ms)}]{body_line}<{stamp(close)}>")
    return plain, a2, groups


# ------------------------------------------------------------------- fetch

def fetch_lyrics(title, artist, duration, key):
    """(esito, dati). esito: found | no_match | not_word | error."""
    status, body = api_get("/v1/tracks/search", {
        "title": title,
        "artist": artist or None,
        "duration": round(duration) if duration else None,
    }, key)
    if status != 200:
        return "error", body.get("error") or f"http_{status}"
    hit = pick_result((body.get("Body") or {}).get("results"), title, artist, duration)
    if not hit:
        return "no_match", None

    status, payload = api_get(f"/v1/lyrics/{quote(str(hit['id']))}", None, key)
    if status != 200:
        return "error", payload.get("error") or f"http_{status}"
    data = payload.get("Body") or {}
    if data.get("Type") != "Syllable":
        return "not_word", {"track": hit, "type": data.get("Type"), "source": data.get("source")}

    plain, a2, groups = build(data)
    if not a2:
        return "error", "conversione vuota"
    problems = validate(a2)
    if problems:
        return "error", f"{len(problems)} righe non valide: {problems[0]}"

    attribution = data.get("UploadAttribution") or {}
    upload = attribution.get("Uploader") or {}
    maker = attribution.get("Maker") or {}
    return "found", {
        "track": hit,
        "type": data.get("Type"),
        "source": data.get("source"),
        "plain": plain,
        "a2": a2,
        "groups": len(groups),
        "words": sum(len(WORD_STAMP.findall(line)) for line in a2),
        "uploader": (upload.get("username"), upload.get("url")),
        "maker": (maker.get("username"), maker.get("url")),
    }


# -------------------------------------------------------------------- audio

def first_tag(tags, keys):
    for key in keys:
        value = tags.get(key)
        if value is None:
            continue
        if isinstance(value, (list, tuple)):
            value = value[0] if value else ""
        text = str(value).strip()
        if text:
            return text
    return ""


def audio_meta(path):
    media = MediaFile(path)
    tags = getattr(media, "tags", None) or {}
    title = first_tag(tags, ("title", "\xa9nam", "TIT2"))
    artist = first_tag(tags, ("artist", "\xa9art", "\xa9ART", "TPE1", "albumartist", "aART"))
    stem = path.stem
    if not title and " - " in stem:
        title = stem.split(" - ", 1)[1]
    if not artist and " - " in stem:
        artist = stem.split(" - ", 1)[0]
    # "06 - annab3lle": il prefisso e' il numero di traccia, non un artista.
    if artist and re.fullmatch(r"[\s\d._#-]+", artist):
        artist = ""
    length = float(getattr(getattr(media, "info", None), "length", 0) or 0)
    return title.strip() or stem, artist.strip(), length


def credit_line(result):
    parts = []
    uploader, uploader_url = result.get("uploader") or (None, None)
    maker, maker_url = result.get("maker") or (None, None)
    if uploader:
        parts.append(f"sync di {uploader}" + (f" ({uploader_url})" if uploader_url else ""))
    if maker:
        parts.append(f"maker {maker}" + (f" ({maker_url})" if maker_url else ""))
    source = {"spicy_lyrics": "Spicy Lyrics", "apple_music": "Apple Music",
              "spotify": "Spotify"}.get(result.get("source"), "Spicy Lyrics")
    return f"[by:{source}" + ("" if not parts else " - " + " / ".join(parts)) + "]"


# --------------------------------------------------------------------- tags

def kind_of(path):
    suffix = path.suffix.lower()
    if suffix in (".m4a", ".mp4", ".m4b"):
        return "mp4"
    if suffix == ".flac":
        return "flac"
    if suffix in (".webm", ".weba"):
        return "webm"
    return None


def fields(kind):
    """(campo del testo a righe, campo A2) come li legge EmbeddedLyrics."""
    if kind == "mp4":
        return "©lyr", f"----:{MEAN}:{WORD_FIELD}"
    return "LYRICS", WORD_FIELD


def text_of(value):
    if isinstance(value, (list, tuple)):
        value = value[0] if value else ""
    if isinstance(value, MP4FreeForm):
        return bytes(value).decode("utf-8", "replace")
    return str(value)


def snapshot(media):
    """Tutti i tag come stringhe, per accorgersi se qualcosa cambia."""
    out = {}
    for key, value in (media.tags or {}).items():
        out[str(key)] = text_of(value)
    return out


def current_word_field(path):
    kind = kind_of(path)
    if not kind:
        return ""
    media = MediaFile(path)
    if media is None or media.tags is None:
        return ""
    return text_of(media.tags.get(fields(kind)[1])).strip()


def write_tags(path, plain, a2, before_tags):
    """Scrive i due campi e rilegge: (rapporto, ok)."""
    kind = kind_of(path)
    text_field, word_field = fields(kind)
    media = MediaFile(path)
    if media is None:
        return {"errore": "formato non riconosciuto"}, False
    if media.tags is None:
        media.add_tags()

    length_before = float(getattr(media.info, "length", 0) or 0)
    media[text_field] = ["\n".join(plain)]
    if kind == "mp4":
        media[word_field] = [MP4FreeForm("\n".join(a2).encode("utf-8"),
                                        dataformat=MP4FreeForm.FORMAT_TEXT)]
    else:
        media[word_field] = ["\n".join(a2)]
    media.save()

    check = MediaFile(path)
    tags = check.tags or {}
    read_plain = text_of(tags.get(text_field)).splitlines()
    read_words = text_of(tags.get(word_field)).splitlines()
    length_after = float(getattr(check.info, "length", 0) or 0)
    others_before = {k: v for k, v in before_tags.items() if k not in (text_field, word_field)}
    others_after = {k: v for k, v in snapshot(check).items() if k not in (text_field, word_field)}
    report = {
        "©lyr" if kind == "mp4" else "LYRICS": f"{len(read_plain)} righe",
        "BITCHORD_LYRICS": f"{len(read_words)} righe",
        "altri tag intatti": others_before == others_after,
        "durata": f"{length_before:.3f}s -> {length_after:.3f}s",
        "byte": path.stat().st_size,
    }
    ok = (read_plain == plain and read_words == a2
          and others_before == others_after and abs(length_before - length_after) < 0.001)
    return report, ok


# --------------------------------------------------------------------- main

def targets(arguments):
    out = []
    for argument in arguments:
        path = Path(argument)
        if path.is_dir():
            out += sorted(p for p in path.iterdir() if p.suffix.lower() in AUDIO)
        elif path.is_file():
            out.append(path)
        else:
            print(f"  ? non esiste: {path}")
    return out


def main():
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    arguments, dry, force, offset_s = [], False, False, 0.0
    index = 0
    argv = sys.argv[1:]
    while index < len(argv):
        argument = argv[index]
        if argument == "--dry":
            dry = True
        elif argument == "--force":
            force = True
        elif argument == "--offset":
            index += 1
            offset_s = float(argv[index])
        elif argument.startswith("--offset="):
            offset_s = float(argument.split("=", 1)[1])
        elif argument.startswith("-"):
            print(__doc__)
            return 2
        else:
            arguments.append(argument)
        index += 1

    if not arguments:
        print(__doc__)
        return 2

    key = api_key()
    files = targets(arguments)
    if not files:
        print("nessun file audio da guardare")
        return 1

    cache = {}
    if CACHE_FILE.exists():
        try:
            cache = json.loads(CACHE_FILE.read_text(encoding="utf-8"))
        except Exception:
            cache = {}
    restore = {}
    if RESTORE_FILE.exists():
        try:
            restore = json.loads(RESTORE_FILE.read_text(encoding="utf-8"))
        except Exception:
            restore = {}

    if key:
        print("chiave: ok")
    else:
        print("chiave: ASSENTE — creala su https://developers.spicylyrics.org "
              "e incollala in spicy.key")
    print(f"file: {len(files)} | offset: {offset_s:+.3f}s | {'dry run' if dry else 'scrivo'}")
    if not key:
        return 1

    offset_ms = round(offset_s * 1000)
    counts = {"scritti": 0, "gia' word-by-word": 0, "solo righe": 0,
              "non trovato": 0, "errore": 0, "saltato": 0}
    failures = 0

    for path in files:
        print("=" * 88)
        print(path.name)
        kind = kind_of(path)
        if not kind:
            print(f"  {path.suffix}: BitChord non legge testi incorporati da qui "
                  f"(m4a, flac e webm si')")
            counts["saltato"] += 1
            continue

        existing = current_word_field(path)
        if existing and not force:
            if WORD_STAMP.search(existing):
                print("  gia' word-by-word (BITCHORD_LYRICS con tempi di parola): lascio com'e'")
                counts["gia' word-by-word"] += 1
                continue

        title, artist, duration = audio_meta(path)
        print(f"  tag: {title} / {artist or '?'} / {duration:.1f}s")

        cached = cache.get(str(path))
        if cached and cached.get("a2") and not force:
            print("  cache: gia' scaricato")
            status, result = "found", cached
        else:
            status, result = fetch_lyrics(title, artist, duration, key)
            if status == "found":
                cache[str(path)] = result
                time.sleep(0.4)
        if status == "found" and offset_ms:
            result = dict(result)
            result["plain"], result["a2"] = shifted(result, offset_ms)

        if status == "no_match":
            print("  nessun brano corrispondente nella ricerca")
            counts["non trovato"] += 1
            continue
        if status == "error":
            print(f"  errore: {result}")
            counts["errore"] += 1
            failures += 1
            continue
        if status == "not_word":
            track = result.get("track") or {}
            print(f"  solo {result.get('type')} ({result.get('source')}) per "
                  f"{track.get('title')} — niente tempi di parola, non scrivo")
            counts["solo righe"] += 1
            continue

        track = result.get("track") or {}
        source = {"spicy_lyrics": "community", "apple_music": "Apple Music",
                  "spotify": "Spotify"}.get(result.get("source"), result.get("source"))
        print(f"  trovato: {track.get('title')} — {', '.join(track.get('artists') or [])}"
              f" [{source}, {result.get('type')}]")
        print(f"  righe: {len(result['a2'])} | parole: {result.get('words')}"
              f" | cori: {result.get('groups')}")
        print(f"  A2: {result['a2'][0][:96]}")

        if dry:
            continue

        media = MediaFile(path)
        before_tags = snapshot(media)
        key_path = str(path)
        if key_path not in restore:
            restore[key_path] = {"tags": before_tags}
            RESTORE_FILE.write_text(json.dumps(restore, indent=1, ensure_ascii=False),
                                    encoding="utf-8")
            print(f"  backup tag: {RESTORE_FILE.name}")

        plain, a2 = result["plain"], result["a2"]
        report, ok = write_tags(path, plain, a2, before_tags)
        for name, value in report.items():
            print(f"  {name}: {value}")
        print(f"  credito: {credit_line(result)}")
        print(f"  ESITO: {'OK' if ok else 'DA CONTROLLARE'}")
        counts["scritti"] += 1
        if not ok:
            failures += 1

    if not dry and counts["scritti"]:
        CACHE_FILE.write_text(json.dumps(cache, ensure_ascii=False, indent=1),
                              encoding="utf-8")
    print("=" * 88)
    print(" | ".join(f"{name}: {value}" for name, value in counts.items() if value)
          or "niente da fare")
    return 0 if not failures else 1


def shifted(result, offset_ms):
    """Le stesse righe con i tempi spostati (per --offset su un risultato in cache)."""
    def move(line):
        return re.sub(r"<(\d{1,3}):(\d{2})[.:](\d{2,3})>",
                      lambda m: "<" + stamp(max(0, (int(m.group(1)) * 60000
                                                    + int(m.group(2)) * 1000
                                                    + (int(m.group(3)) * 10
                                                       if len(m.group(3)) == 2
                                                       else int(m.group(3)))) + offset_ms)) + ">",
                      line)
    return [move(line) for line in result["plain"]], [move(line) for line in result["a2"]]


if __name__ == "__main__":
    sys.exit(main())
