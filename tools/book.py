"""Typeset the local book from its Markdown, metadata and vector figures."""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from formatting import link_references, preprocess_tables

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
OUT = ROOT / ".build"
META = json.loads((ROOT / "book.json").read_text())
NAME = META["slug"]
PART = META["volume"]
SOURCE = ROOT / f"{NAME}.md"
ENV = dict(os.environ, XDG_CACHE_HOME=str(OUT / "cache"))
ENGINE = ["xelatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode"]


def run(*cmd, cwd=OUT, input=None):
    p = subprocess.run(cmd, cwd=cwd, env=ENV, input=input, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(p.stdout[-2000:])
    return p.stdout


def figures():
    for src in sorted((ROOT / "figures").glob("*.tex")):
        folder = OUT / src.stem
        folder.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, folder / "diagram.tex")
        for f in ["illustration.tex", "palette.tex"]:
            shutil.copyfile(TOOLS / f, folder / f)
        for _ in range(2):
            run(*ENGINE, "illustration.tex", cwd=folder)
        log = (folder / "illustration.log").read_text(errors="replace")
        if "Missing character" in log:
            raise ValueError(f"Missing glyph in {src}")
        shutil.copyfile(folder / "illustration.pdf", OUT / (src.stem + ".pdf"))
        run("pdftocairo", "-png", "-singlefile", "-r", "230",
            src.stem + ".pdf", src.with_suffix(""))


def setup():
    if not re.fullmatch(r"\d{4}-\d{4}-\d{4}-\d{3}[\dX]", META["orcid"]):
        raise ValueError("Invalid author identifier")
    doi = META["publication_doi"] or ""
    if doi and not re.fullmatch(r"10\.5281/zenodo\.[1-9]\d+", doi):
        raise ValueError("Invalid publication DOI")
    OUT.mkdir(exist_ok=True)
    for f in ("cover.tex", "palette.tex", "page.tex"):
        shutil.copyfile(TOOLS / f, OUT / f)
    header = {
        "seriesname": META["series"], "bookpart": PART,
        "serieslabel": META["series"] if PART != "Introduction" else "A guide to the three volumes",
        "bookauthor": META["author"], "bookdate": META["edition"] + "   /   " + META["date"],
        "bookorcid": META["orcid"], "bookdoi": doi,
        "bookshort": META["title"] if PART != "Introduction" else "Relational Organisation",
        "bookdisplay": META["title"], "booksubtitle": META["subtitle"].replace("Finite Systems", "Finite~Systems"),
        "bookfocus": {"Introduction": 8, "Volume I": 6, "Volume II": 4, "Volume III": 2}[PART]
    }
    (OUT / "names.tex").write_text("".join(
        "\\newcommand{\\" + name + "}{" + str(value) + "}\n" for name, value in header.items()))


def prepare():
    md = SOURCE.read_text()
    prefix, body = md.split("\n## ", 1)
    if not prefix.startswith("# " + META["title"] + "\n\n*" + META["subtitle"] + "*"):
        raise ValueError("Title or subtitle differs from book.json")
    body = "## " + body
    if body.count("## Data availability\n") != 1 or body.count("## Publication details\n") != 1:
        raise ValueError("Missing or repeated publication details")
    body = body.replace("## Data availability\n", "\\clearpage\n\n## Data availability\n")
    body = body.replace("## Publication details\n", "\\section*{Publication details}\n")
    if PART == "Volume III":
        body = body.replace("<!-- new leaf -->", r"\clearpage")
        body = body.replace("<!-- result index -->", "BOOKRESULTINDEX")
    body = re.sub(r"(?m)^<!-- keep (\d+) lines -->$", r"\\Needspace{\1\\baselineskip}", body)
    # The proof index travels with the source edition. A relative file link in
    # a separately downloaded print edition would refer to the reader's disk.
    body = re.sub(r"\[([^\]]+)\]\((?:proofs/[^)]+|results\.csv)\)", r"\1", body)
    body = re.sub(r"(?m)^!\[[^\n]*\]\(figures/([a-z0-9-]+)\.png\)\n\n", r"BOOKPLATE-\1\n\n", body)
    if PART != "Introduction":
        body = "".join(preprocess_tables(body.splitlines(keepends=True)))
    # Separate display equations from prose. Keep the equations themselves intact.
    lines = []
    inside = False
    for line in body.splitlines():
        if line.strip() in ("$$", r"\[", r"\]"):
            if not inside:
                lines.append("")
            lines.append(line)
            if inside:
                lines.append("")
            inside = not inside
        else:
            lines.append(line)
    if inside:
        raise ValueError("Unpaired display delimiter")
    body = "\n".join(lines)
    body = re.sub(r"(?m)^(?=## (?:Part [IVX]+ |Appendix [A-Z]|References))", lambda _: "\\clearpage\n\n", body)
    body = re.sub(r"(?m)^(?=\*\*(?:Definition|Example|Theorem|Proposition|Lemma|Construction|Remark|Corollary) )",
                  lambda _: "\\roomfor{62pt}\n\n", body)
    return body


def typeset():
    md = prepare()
    args = ["pandoc", "-f", "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables-fancy_lists",
            "-t", "latex", "--standalone", "--pdf-engine=xelatex", "--wrap=none",
            "--shift-heading-level-by=-1", "--toc", "--toc-depth=2",
            "--include-in-header=names.tex", "--include-in-header=page.tex",
            "--include-before-body=cover.tex", "-V", "fontsize=11pt", "-V", "linestretch=1.10",
            "-V", "geometry=a4paper,top=26mm,bottom=24mm,left=25mm,right=25mm",
            "-V", "colorlinks=true", "-V", "linkcolor=accent", "-V", "urlcolor=accent",
            "-M", "title-meta=" + META["title"], "-M", "author-meta=" + META["author"], "-o", "book.tex"]
    warnings = run(*args, input=md)
    if warnings.strip():
        raise ValueError(warnings[:800])
    path = OUT / "book.tex"
    text = path.read_text()
    # Allow a heading and the opening lines of its argument to travel together.
    text = re.sub(r"(?m)^(?=\\section\{)", lambda _: "\\roomfor{146pt}\n", text)
    text = re.sub(r"(?m)^(?=\\sub(?:sub)?section\{)", lambda _: "\\roomfor{100pt}\n", text)
    text = text.replace("\\begin{quote}\n\\textbf{Axiom A0", "\\roomfor{182pt}\n\\begin{quote}\n\\textbf{Axiom A0")
    text = text.replace("ea,ae,ba,bc,bd,cd,da,db", r"ea,ae,ba,bc,\allowbreak bd,cd,da,db")
    text = re.sub(r"\\textbf\{((?:Theorem|Definition|Proposition|Lemma|Corollary|Construction|Example|Remark|Axiom) [^{}\n]+)\}",
                  lambda m: r"\textcolor{accent}{" + m[0] + "}", text)
    text, count = re.subn(r"(?m)^BOOKPLATE-([a-z0-9-]+)\s*\n+([^\n]+)",
                           lambda m: "\\bookfigure{" + m[1] + ".pdf}{" + m[2] + "}", text)
    if count != len(list((ROOT / "figures").glob("*.tex"))) or "BOOKPLATE-" in text:
        raise ValueError("Check the figure inventory and captions")
    text = link_references(text, wrap_locators=(PART == "Volume III"))
    if PART == "Volume III":
        from navigation import navigate
        text = navigate(text, SOURCE.read_text())
    before, heading, details = text.partition(r"\section{Data availability}\label{data-availability}")
    if not heading:
        raise ValueError("Missing data availability section")
    # Do not introduce printer's hyphens into the paths readers need to copy.
    details = re.sub(r"\\texttt\{[^{}]+\}", lambda m: r"\mbox{" + m[0] + "}", details)
    text = before + heading + "\n\\raggedright\n" + details
    path.write_text(text)
    for iteration in range(4):
        run(*ENGINE, "book.tex")
        log = (OUT / "book.log").read_text(errors="replace")
        if iteration and "Rerun to get" not in log and "Table widths have changed" not in log:
            break
    warnings = [line for line in log.splitlines() if any(key in line for key in (
        "Missing character", "Overfull", "undefined references", "Rerun to get", "Table widths have changed"))]
    (OUT / "diagnostics.txt").write_text("\n".join(warnings))
    if warnings:
        print("\n".join(warnings[:12]))
    if any("Overfull" not in w for w in warnings):
        raise ValueError("See .build/diagnostics.txt")
    printed = run("pdftotext", "-layout", "book.pdf", "-").split("\f")
    if (META["orcid"] not in printed[0] or "Publication details" not in printed[-2]
            or "Data availability" not in printed[-2]):
        raise ValueError("Check cover and publication details")
    if META["publication_doi"] and (META["publication_doi"] not in printed[0]
                                   or META["software_doi"] not in printed[-2]):
        raise ValueError("Check the printed manuscript and software DOIs")
    shutil.copyfile(OUT / "book.pdf", ROOT / (NAME + ".pdf"))
    print(PART, "·", count, "figures ·", len(warnings), "layout diagnostics")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--figures-only", action="store_true")
    args = cli.parse_args()
    setup()
    figures()
    if not args.figures_only:
        typeset()
