# What Present Relations Determine

*Hidden Histories, Recoverability, and Prediction*

**Serdar Yaman** · [ORCID 0009-0005-8060-5126](https://orcid.org/0009-0005-8060-5126) · The Mathematics of Relational Organisation · Volume I · Review edition · December 2026

[Read the PDF](what-present-relations-determine.pdf) · [Read in Markdown](what-present-relations-determine.md) · [Notation](CONVENTIONS.md) · [Sections](sections.csv) · [Proofs](proofs/README.md)

A receiver has just changed from blue to red. Is red the form it held immediately before the preceding change?

![Red, blue, red returns to the starting form. Green, blue, red ends with the same change, without returning.](figures/return.png)

Even knowing that red occurred earlier can leave this question open. In red, green, blue, red the preceding change was from green to blue.

Suppose the reader knows the complete present and the permitted pair of routes. Either route can be used at each visit and the choice goes unreported. Can the reader recover the previous change? Can the reader predict the form held after the next attempt, including a silent one?

## Reading the argument

| Begin with | Then ask |
|---|---|
| §§1–2 · Reports and histories | When does a report settle a question? What can the two readers in [Figure 2.1](figures/divisions.png) tell from their own contacts? |
| §3 · A response with no preferred form | Why do the requirements on two inputs force three colours? |
| §§4–5 · Silent visits and switching | Why can two matrices disagree on a later reading without changing the answer? When does one measurement suffice? |
| §§6–7 · Exchange and selection | How do ten contacts on the [five-role network](figures/contacts.png) let a third participant carry the missing form? |
| §§8–9 · Recall and prediction | What does the next attempt tell us about the past? What if every future attempt is predictable? |

For a short route, compare Theorem 8.2 with Corollary 8.4. Varying the known pair at the same present and directed counts gives [all four combinations](figures/four-answers.png) of recall and one-step agreement. No probabilities are assigned to the routes. A and C agree for [two attempts at this launch](figures/horizons.png) and can differ on the third.

For finite permutations with every switch allowed, [Theorem 2.7](proofs/Statements.md#matched-horizons) turns agreement at every future horizon into agreement at every past depth, with matching reports. When only the attempt count is reported, predicting every held form determines the earlier form at a live visit. Proposition 6.5 explains why observing just the changes gives different information.

## Assumptions and formal record

A0 asks for an actual witness in a proposed domain. Appendix A sets out its limits. The comparison of forms, admissible histories and rules for contact enter explicitly. The order selected in Theorem 7.2 is unique within its stated catalogue. Later examples enlarge that class.

The [statement index](proofs/Statements.md) connects 36 numbered entries with 194 Lean theorem types and their transitive axiom dependencies. The [proof guide](proofs/README.md) identifies the written steps, including the general rank argument in §5.1. A fresh Lean kernel replay checked 640 logical declarations in 31 modules. The namespace `CfD` preserves the identifiers used by the later volumes.

Volume II can be read independently. Volume III, §47.1 asks which predictions survive when a finite interaction supplies a particular binary reading.

## Reading and reproducing this edition

The [PDF](what-present-relations-determine.pdf) and [Markdown](what-present-relations-determine.md) can be read on their own. The [result index](results.csv) gives the PDF page and Markdown line for each numbered entry. To verify the distributed files without building Lean, use `python3 -B tools/release.py` with Python 3.10 or later. The [SHA-256 manifest](SHA256SUMS) covers this project, excluding itself and local build products.

The Lean development builds independently. No other volume is required.

For a full check use Make, Python 3.10 or later, Poppler and Elan with the pinned Lean 4.36.0 toolchain. Lake needs network access for the first dependency download unless the packages are already available. From the project root run

```sh
(cd lean && lake exe cache get)
make check
python3 -B tools/statements.py
```

Run `make examples` with Python alone for the [finite calculations](examples/checks.py). They include the directed splits in §2.4, the matrix and rank examples in §5, the ten contacts in §7 and the two histories that connect §8 with Figure 1.1. The last command above checks the printed theorem index against Lean and verifies the figure captions and proof endings in the PDF.

`make lean-check` runs the proof checks separately. The [verification record](proofs/verification.json) reports the exact configuration, module hashes, allowed logical dependencies and declaration counts. The replay includes generated declarations. The proof guide explains how those counts relate to the text.

To typeset the book, install Pandoc, XeLaTeX with TikZ and the standard LaTeX packages, and Poppler including `pdftocairo` and `pdftotext`. Run `make pdf`. It regenerates figures and page locations. Font and tool versions can change pagination and PDF bytes. Check the original files before rebuilding. The introduction and the other volumes use the same page design. Rebuilding only this PDF does not require their sources.

The [numbering concordance](proofs/addresses.tsv) translates earlier result numbers. Each entry has a stable key. For example, `matched-horizons` identifies the theorem on agreement in both directions.

## Citation and reuse

Serdar Yaman, *What Present Relations Determine — Hidden Histories, Recoverability, and Prediction*. The Mathematics of Relational Organisation · Volume I, review edition, December 2026. [10.5281/zenodo.25184162](https://doi.org/10.5281/zenodo.25184162)

For a formal claim, cite the section or result number, the Lean declaration and the [formal companion](CITATION.cff), version 1.0.0. [10.5281/zenodo.25184290](https://doi.org/10.5281/zenodo.25184290)

The [reference environment](ENVIRONMENT.md) lists the build tools and external dependencies.

**© 2026 Serdar Yaman. All rights reserved.**

Readers may download and read this review edition for personal use. This permission excludes redistribution, republication and sale, including print-on-demand copies. Applicable legal exceptions and independent platform permissions remain unaffected. See the [personal reading terms](LICENSE-DOCS). Only the original Lean 4 and Python code is released under [Apache 2.0](LICENSE-CODE). See [licence scope](LICENSING.md).

## Authorship and use of AI

Serdar Yaman developed the framework, chose the research questions and directed the work. He used large language models and AI agents extensively to develop and refine mathematical definitions, theorem statements and proofs, to produce the Lean formalisations and to draft and revise the text. The author takes responsibility for the mathematics, software and interpretations.
