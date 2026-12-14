"""Locate each numbered entry in the printed book and list all source headings."""
import argparse
import csv
import io
import json
from pathlib import Path
import re
import subprocess
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
CLAIM = re.compile(r"^\*\*([A-Za-z -]+) ((?:[A-Z]\.)?\d+(?:\.\d+)?[a-z]?) \((.+?)\)\.\*\*")
NUMBER = re.compile(r"^\*\*(?:Theorem|Proposition|Lemma|Definition|Remark|Example|Corollary|Construction) \S*\d")
HEADING = re.compile(r"^(#{2,4}) (.*)")
RESULT_FIELDS = ["volume", "id", "kind", "title", "page", "source", "line", "section"]
SECTION_FIELDS = ["volume", "level", "heading", "source", "line"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def save(path, fields, rows, write):
    buf = io.StringIO()
    out = csv.DictWriter(buf, fields, lineterminator="\n")
    out.writeheader()
    out.writerows(rows)
    if write:
        path.write_text(buf.getvalue())
    else:
        require(path.read_text() == buf.getvalue(), f"Stale {path.name}")


def inventory(directory):
    meta = json.loads((directory / "book.json").read_text())
    volume = meta["volume"]
    source = directory / (meta["slug"] + ".md")
    pdf = source.with_suffix(".pdf")
    text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"], text=True)
    pages = unicodedata.normalize("NFKC", text).rstrip("\f").split("\f")
    require(all(len(page.strip()) > 90 for page in pages), f"Empty page in {pdf}")
    contents = source.read_text()
    for label in re.findall(r"^\*Figure ([0I]+\.\d+)\.", contents, re.M):
        captions = re.findall(r"(?m)^[ \t]*Figure " + re.escape(label) + r"\.", text)
        require(len(captions) == 1, "Missing or repeated caption " + label)
    results, sections, span = {}, [], {}
    for number, line in enumerate(contents.splitlines(), 1):
        here = dict(volume=volume, source=source.name, line=number)
        if m := HEADING.match(line):
            level = len(m[1])
            span = {k: v for k, v in span.items() if k < level}
            span[level] = m[2]
            sections.append(dict(**here, level=level, heading=m[2]))
        entry = CLAIM.match(line)
        require(entry or not NUMBER.match(line), f"Unparsed label in {volume} at {number}")
        if not entry:
            continue
        kind, key, title = entry.groups()
        prefix = re.escape(title.split()[0].split("-")[0])
        pattern = re.compile(re.escape(kind) + r"\s+" + re.escape(key) + r"\s*\(\s*" + prefix)
        hits = [j for j, page in enumerate(pages, 1) if pattern.search(page)]
        require(len(hits) == 1 and key not in results, f"Ambiguous location for {volume} {key} {hits}")
        results[key] = dict(**here, kind=kind, id=key, title=title, page=hits[0], section=" / ".join(span.values()))
    if volume == "Volume III":
        # The printed index is generated from TeX labels. Compare it against
        # an independent search for the headings in the typeset body.
        rows = re.findall(r"(?m)^[ \t]*([CDMORST]\.\d+)[ \t]+(\w+)[ \t]+[^\n]+?[ \t]+(\d+)[ \t]*$", text)
        expected = [(key, entry["kind"], str(entry["page"])) for key, entry in results.items()]
        require(sorted(rows) == sorted(expected), "Printed index and result pages disagree")
    print(f"{volume} · {len(pages)} pages · {len(results)} numbered entries · {len(sections)} headings")
    return list(results.values()), sections


def main(write):
    meta = json.loads((ROOT / "book.json").read_text())
    rows, sections = inventory(ROOT)
    save(ROOT / "sections.csv", SECTION_FIELDS, sections, write)
    require(rows, "No results found")
    save(ROOT / "results.csv", RESULT_FIELDS, rows, write)
    if meta["volume"] != "Introduction":
        return
    topics = {}
    with (ROOT / "topics.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            for vol in ("Volume I", "Volume II", "Volume III"):
                for ident in row[vol].split():
                    if ident == "-":
                        continue
                    key = (vol, ident)
                    require(key not in topics, f"Duplicated assignment {key}")
                    topics[key] = {"introduction": row["Section"], "topic": row["Subject"]}
    combined = []
    for slug in meta["requires"]:
        directory = ROOT.parent / slug
        items, headings = inventory(directory)
        save(directory / "sections.csv", SECTION_FIELDS, headings, False)
        save(directory / "results.csv", RESULT_FIELDS, items, False)
        for item in items:
            combined.append(dict(**item, **topics.pop((item["volume"], item["id"]))))
    require(not topics, f"Unmatched topics {list(topics)}")
    save(ROOT / "concordance.csv", ["introduction", "topic"] + RESULT_FIELDS, combined, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    main(parser.parse_args().write)
