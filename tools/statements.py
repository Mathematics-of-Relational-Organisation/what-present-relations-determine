"""Compare the editorial selection with Lean. Use --write to regenerate the index."""
import argparse
import csv
import json
import re
import subprocess
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory

from verify import ROOT, REPORT, TOOLS, check_sources, lean

PROOFS = ROOT / "proofs"
INTRO = """# Formal statements for What Present Relations Determine

Each entry gives the Lean type with implicit binders exposed, its source module and its transitive axiom dependencies. The [selection](selection.tsv) groups theorems by a stable key such as `matched-horizons`. The [concordance](addresses.tsv) connects that key to the current and previous printed numbers. The [proof guide](README.md) identifies additional written steps.

A0 is the proposition `CfD.Existence.present E` in [Existence.lean](../lean/CfD/Existence.lean). The reader supplies its witness where required. No Lean axiom asserts A0.

The book numbers the short routes from 1. Lean uses `Fin 8` beginning at 0. The extra roles b, c and d have indices 0, 1 and 2 in this list. The book writes their values as w, y and t. Both `K` and `F` denote `ZMod 3`."""


def check_print():
    """Check section-based captions, tables and proof boundaries in this edition."""
    slug = json.loads((ROOT / "book.json").read_text())["slug"]
    md = (ROOT / (slug + ".md")).read_text()
    pdf = subprocess.check_output(["pdftotext", "-layout", ROOT / (slug + ".pdf"), "-"],
                                  text=True)
    labels = re.findall(r"^\*Figure (\d+\.\d+)\.", md, re.M)
    if labels != re.findall(r"^\s*Figure (\d+\.\d+)\.", pdf, re.M):
        raise ValueError("Figure captions differ between the source and the PDF")
    if len(labels) != len(set(labels)) or len(labels) != md.count("](figures/"):
        raise ValueError("Missing or repeated figure number")
    if re.search(r"^\s*\|", pdf, re.M):
        raise ValueError("Check for an unrendered pipe table")
    claims = list(re.finditer(r"^\*\*(?:Proposition|Theorem|Lemma|Corollary|Example) ", md, re.M))
    for claim, end in zip(claims, [m.start() for m in claims[1:]] + [len(md)]):
        body = md[claim.start():end]
        if body.count("**Proof.") != 1 or body.count(r"$\square$") != 1:
            raise ValueError(f"Check proof boundaries for {body.split(' (')[0]}")
    if pdf.count("□") != len(claims):
        raise ValueError("Check the printed proof endings")


def selection():
    groups = defaultdict(list)
    with (PROOFS / "selection.tsv").open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            for item in row["theorems"].split():
                name = row["namespace"] + "." + item
                if not re.fullmatch(r"CfD\.\w+\.\w+", name):
                    raise ValueError(f"Invalid theorem name {name}")
                groups[row["key"]].append(name)
    with (PROOFS / "addresses.tsv").open() as f:
        addresses = list(csv.DictReader(f, delimiter="\t"))
    with (ROOT / "results.csv").open() as f:
        results = list(csv.DictReader(f))
    keys = [row["key"] for row in addresses]
    if (set(groups) != set(keys) or len(groups) != len(keys)
            or len({r["previous"] for r in addresses}) != len(keys)
            or not all(re.fullmatch(r"[a-z][a-z-]*", k) for k in keys)):
        raise ValueError("The concordance must cover each stable key exactly once")
    if len(results) != len(addresses):
        raise ValueError("The selection must cover every result")
    for result, address in zip(results, addresses):
        if any(result[f] != address[f] for f in ("id", "kind", "title")):
            raise ValueError(f"Check the printed address for {address['key']}")
        result["key"] = address["key"]
    names = [n for group in groups.values() for n in group]
    if len(names) != len(set(names)):
        raise ValueError("Each selected theorem should appear only once")
    return groups, results, names


def query(names):
    report = json.loads(REPORT.read_text())
    modules = ", ".join("`" + m for m in sorted(report["source_sha256"]))
    inspect = (TOOLS / "Inspect.lean.in").read_text().replace("MODULES", modules)
    with TemporaryDirectory(dir=ROOT) as folder:
        file = Path(folder) / "Statements.lean"
        file.write_text("import CfD\n" + inspect + "\n" +
                        "".join(f"#check @{name}\n" for name in names))
        output = lean("-R", folder, file)
    rows, *types = re.split(r"(?m)(?=^@?CfD\.\w+\.\w+ :)", output.strip())
    facts = {n: (owner, kind, deps) for owner, n, kind, deps, _ in
             map(json.loads, rows.splitlines())}
    if len(facts) != report["logical_declarations"] or len(types) != len(names):
        raise ValueError("Inconsistent Lean inventory or printout")
    blocks = {}
    for name, printed in zip(names, types):
        owner, kind, deps = facts[name]
        if kind != "theorem" or printed.split()[0].lstrip("@") != name:
            raise ValueError(f"Expected theorem {name}")
        link = "../lean/" + owner.replace(".", "/") + ".lean"
        axioms = ", ".join(sorted(deps)) or "none"
        blocks[name] = (f"[{owner}.lean]({link}) · Logical axioms used — {axioms}\n\n"
                        f"```lean\n{printed.strip()}\n```")
    return blocks


def main(write):
    check_sources()
    check_print()
    groups, results, names = selection()
    blocks = query(names)
    parts = [INTRO]
    for r in results:
        parts.append(f'<a id="{r["key"]}"></a>\n\n## {r["kind"]} {r["id"]} — {r["title"]}')
        parts.extend(blocks[name] for name in groups[r["key"]])
    text = "\n\n".join(parts) + "\n"
    target = PROOFS / "Statements.md"
    if write:
        target.write_text(text)
    elif text != target.read_text():
        raise SystemExit("Statements.md differs from Lean or the result selection")
    print("Wrote" if write else "Verified", len(groups), "headings and", len(names),
          "theorem types, owners, links and transitive axiom sets")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    main(parser.parse_args().write)
