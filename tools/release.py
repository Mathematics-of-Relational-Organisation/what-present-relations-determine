"""Check local links and publishable files. Only --write updates SHA256SUMS."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SUMS = ROOT / "SHA256SUMS"
OMIT = {".git", ".lake", ".build", ".idea", ".vscode", "__pycache__"}


def files():
    for folder, subdirs, names in os.walk(ROOT):
        subdirs[:] = [d for d in subdirs if d not in OMIT]
        for child in subdirs:
            if (Path(folder) / child).is_symlink():
                raise ValueError(f"Directory link {child}")
        for name in names:
            f = Path(folder) / name
            if f == SUMS or name in {".DS_Store", ".git"} or name.endswith(("~", ".pyc", ".swp", ".pyo")):
                continue
            if f.is_symlink() or re.search(r"\.(?:olean|ilean|ir)(?:\.|$)", name):
                raise ValueError(f"Unexpected build product or symbolic link {f}")
            yield f


def links(source, text):
    text = re.sub(r"(?ms)^```[^\n]*\n.*?^```[ \t]*$", "", text)
    text = re.sub(r"(?s)\$\$.*?\$\$", "", text)
    for path in re.findall(r"\]\(([^)\s]+)\)", text):
        path = path.strip("<>")
        if path.startswith(("#", "http:", "https:", "mailto:")):
            continue
        resolved = (source.parent / unquote(urlsplit(path).path)).resolve()
        if resolved != SUMS and (not resolved.is_relative_to(ROOT) or not resolved.exists()):
            raise ValueError(f"Invalid local link in {source.name} to {path}")


def digest():
    meta = json.loads((ROOT / "book.json").read_text())
    for name in ("README.md", "CITATION.cff", "LICENSE", "LICENSE-DOCS", "LICENSE-CODE", "LICENSING.md",
                 "ENVIRONMENT.md", "DEPENDENCIES.json", "proofs/README.md", "proofs/verification.json", "lean/lake-manifest.json",
                 "lean/lean-toolchain", "results.csv", "sections.csv", meta["slug"]+".md", meta["slug"]+".pdf"):
        if not (ROOT / name).is_file():
            raise ValueError(f"Missing {name}")
    manifest = []
    for f in sorted(files(), key=lambda p: p.relative_to(ROOT).as_posix()):
        rel = f.relative_to(ROOT).as_posix()
        data = f.read_bytes()
        if f.suffix == ".md":
            links(f, data.decode())
        if re.search(rb"/(?:Volumes/|Users/|private/var/|home/[^/]+/)", data):
            raise ValueError(f"Machine-specific location in {rel}")
        if re.search(rb"-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----|github_pat_[a-zA-Z0-9_]{32,}|"
                     rb"gh[pousr]_[a-zA-Z0-9]{30,}|AKIA[A-Z0-9]{16}|sk-(?:proj-)?[\w-]{36,}", data):
            raise ValueError(f"Possible private credential in {rel}")
        manifest.append(f"{hashlib.sha256(data).hexdigest()}  {rel}\n")
    return manifest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    items = digest()
    if args.write:
        SUMS.write_text("".join(items))
    else:
        changes = set(items).symmetric_difference(SUMS.read_text().splitlines(keepends=True))
        if changes:
            raise SystemExit("Files differ from SHA256SUMS\n" + "\n".join(
                sorted({line[66:].strip() for line in changes})))
    print("Recorded" if args.write else "Verified", len(items), "files and local Markdown links")
