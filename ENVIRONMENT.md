# Reproducing the edition

Check the distributed bytes before rebuilding anything. Run `python3 -B tools/release.py` in a manuscript directory. The manifest covers the manuscript, generated files, verification record and local sources. Its own digest is recorded alongside the distribution. Build directories and downloaded packages are excluded.

## Reference environment

| Component | Edition preparation environment |
|---|---|
| Lean | 4.36.0 via Elan, specified in `lean/lean-toolchain` |
| Mathlib | 4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Other Lean packages | Exact revisions in `lean/lake-manifest.json` |
| Local Lean packages | Sibling directories listed in `book.json` and `DEPENDENCIES.json` |
| Python | CPython 3.13.3, standard library for the distributed examples and checks |
| Typesetting | Pandoc 3.9.0.2 and XeTeX 0.999998 from TeX Live 2026, including TikZ |
| PDF utilities | Poppler 26.04.0, including `pdftotext`, `pdfinfo` and `pdftocairo` |

Use a UTF-8 environment, Make and Python 3.10 or later. Start in the extracted manuscript directory. Keep dependent directories side by side with their original names. Run `(cd lean && lake exe cache get)` for each in dependency order to obtain the pinned external libraries. A first installation needs network access. Run `make check` and the additional statement checks in the README. The kernel replay covers the formal declarations in the audit. Read the proof guide for written arguments and the scope of the formal statements.

Run `make pdf` only in a working copy. The figure sources, Markdown and typesetting templates determine the printed layout. Local fonts, PDF timestamps and tool versions can change pagination or file bytes. The templates prefer DejaVu Sans Mono with Menlo as a fallback. A rebuild is not an integrity check on the distributed PDF.
