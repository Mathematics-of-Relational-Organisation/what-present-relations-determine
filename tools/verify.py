"""Check the book's logical declarations, including those of its prerequisites."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parent
ROOT = TOOLS.parent
REPORT = ROOT / "proofs" / "verification.json"


def metadata(project):
    return json.loads((project / "book.json").read_text())


def inventory():
    modules, digests, settings = {}, {}, {}
    projects = [ROOT.parent / s for s in metadata(ROOT)["requires"]] + [ROOT]
    for project in projects:
        lean = project / "lean"
        meta = metadata(project)
        for config in ["lake-manifest.json", "lakefile.toml", "lean-toolchain"]:
            settings[f'{meta["slug"]}/{config}'] = hashlib.sha256((lean / config).read_bytes()).hexdigest()
        sources = list(lean.glob("*.lean"))
        for folder in lean.iterdir():
            if folder.is_dir() and not folder.name.startswith("."):
                sources.extend(folder.rglob("*.lean"))
        for source in sources:
            path = source.relative_to(lean)
            if any(p.startswith(".") for p in path.parts):
                continue
            rel = Path(*path.parts[1:]) if path.parts[0] in meta["leanRoots"][1:] else path
            name = ".".join(rel.with_suffix("").parts)
            if name in modules:
                raise ValueError(f"Duplicate module {name}")
            # This intentionally strict first check also flags placeholders in comments.
            if re.search(r"\b(sorry|admit|native_decide|implemented_by)\b", source.read_text()):
                raise ValueError(f"Review forbidden proof shortcut in {source}")
            modules[name] = meta["slug"]
            digests[name] = hashlib.sha256(source.read_bytes()).hexdigest()
    if not modules:
        raise ValueError("Empty inventory")
    return modules, digests, settings


def check_sources():
    pinned = json.loads((ROOT / "DEPENDENCIES.json").read_text())
    if list(pinned) != metadata(ROOT)["requires"]:
        raise ValueError("The list of sibling editions differs from book.json")
    for slug, entry in pinned.items():
        sibling = ROOT.parent / slug
        if not (sibling / "SHA256SUMS").is_file():
            raise ValueError(f"Unpack the {slug} companion beside this directory")
        actual = hashlib.sha256((sibling / "SHA256SUMS").read_bytes()).hexdigest()
        if actual != entry["manifest_sha256"] or metadata(sibling)["version"] != entry["version"]:
            raise ValueError(f"Wrong sibling edition for {slug}. See DEPENDENCIES.json")
    modules, sources, settings = inventory()
    report = json.loads(REPORT.read_text())
    if (sources != report["source_sha256"] or settings != report["configuration_sha256"]
            or len(modules) != report["modules"]):
        raise ValueError("The source or package configuration differs from the audit")
    print("Source hashes match the recorded audit for", len(modules), "modules")


def lean(*args):
    run = subprocess.run(["lake", "env", "lean", *args], cwd=ROOT / "lean",
                         capture_output=True, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout[-2500:] + run.stderr[-1600:])
    return run.stdout


def inspect(names):
    with TemporaryDirectory(dir=ROOT) as tmp:
        probe = Path(tmp) / "Inspect.lean"
        code = "".join(f"import {m}\n" for m in names)
        body = (TOOLS / "Inspect.lean.in").read_text()
        probe.write_text(code + body.replace("MODULES", ", ".join(chr(96)+m for m in names)))
        lines = lean("-R", tmp, probe).splitlines()
    rows = [json.loads(line) for line in lines if line.strip()]
    graph = {name: set(refs) for _, name, _, _, refs in rows}
    if not graph or len(graph) != len(rows):
        raise ValueError("Empty or duplicate declarations")
    # Check directed references in types and values, excluding bookkeeping
    # such as the list of constructors stored on an inductive type.
    runtime = {n for _, n, k, _, _ in rows if k == "partial"}
    logical = {n: refs for n, refs in graph.items() if n not in runtime}
    for n in runtime:
        if not n.endswith("._unsafe_rec") or n.removesuffix("._unsafe_rec") not in logical:
            raise ValueError(f"Unrecognised partial declaration {n}")
    for n, refs in logical.items():
        if not refs.issubset(logical):
            raise ValueError((n, "Dependency outside the local logical inventory", refs - logical.keys()))
    list(TopologicalSorter(logical).static_order())
    paths = ROOT / "proofs" / "paths.json"
    if paths.exists():
        chains = json.loads(paths.read_text())
        for chain in chains:
            for first, second in zip(chain, chain[1:]):
                if second not in logical[first]:
                    raise ValueError(f"Dependency missing between {first} and {second}")
        print("Checked", len(chains), "paths through types or proof terms", flush=True)
    return {
        "logical_declarations": len(logical),
        "theorems_including_generated": sum(k == "theorem" for _, _, k, _, _ in rows),
        "compiler_only_partial_evaluators": sorted(runtime),
        "axioms_used": sorted({ax for _, _, _, axioms, _ in rows for ax in axioms}),
    }


def audit():
    modules, sources, settings = inventory()
    names = sorted(modules)
    print("Inspecting", len(names), "modules", flush=True)
    result = inspect(names)
    replay = lean("--run", TOOLS / "Replay.lean", *names).strip()
    print(replay, flush=True)
    expected = f'REPLAY {len(names)} modules {result["logical_declarations"]} logical declarations '
    match = re.fullmatch(re.escape(expected) + r"(\d+) duplicate theorems", replay)
    if not match or (modules, sources, settings) != inventory():
        raise ValueError("Replay and inventory disagree, or the sources changed")
    result.update(
        modules=len(names), source_sha256=sources, configuration_sha256=settings,
        modules_per_repository={slug: list(modules.values()).count(slug) for slug in set(modules.values())},
        identical_duplicate_theorems=int(match[1]),
        toolchain=(ROOT / "lean" / "lean-toolchain").read_text().strip(),
    )
    return json.dumps(result, sort_keys=True, indent=2) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the report after a successful audit")
    parser.add_argument("--sources", action="store_true", help="only compare module and configuration hashes")
    options = parser.parse_args()
    if options.sources:
        check_sources()
        raise SystemExit(0)
    result = audit()
    if options.write:
        REPORT.parent.mkdir(exist_ok=True)
        REPORT.write_text(result)
    elif REPORT.read_text() != result:
        raise SystemExit("Results differ from proofs/verification.json. Review before updating the report.")
    print("Verified", metadata(ROOT)["volume"])
