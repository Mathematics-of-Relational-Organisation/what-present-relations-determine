# From a question to a formal statement

Start with a numbered claim in the [result index](../results.csv). The [statement index](Statements.md) groups 194 distinct Lean theorem types under the 36 claims. Each link points to the file declaring the theorem, which can differ from the namespace in its name. A0 is a proposition. Any argument using it must take a witness as a hypothesis.

The [numbering concordance](addresses.tsv) connects the previous and current editions. Each stable key also names an anchor in the statement index. For example, [agreement in both directions](Statements.md#matched-horizons) keeps the key `matched-horizons` when its printed number changes.

| Previous address | Current address |
|---|---|
| Propositions 1.1–1.3 | Appendix A, Propositions A.1–A.3 |
| Theorem 2.6a | [Theorem 2.7](Statements.md#matched-horizons) |
| Proposition 2.7 | [Proposition 2.8](Statements.md#directed-splits) |
| Example 6.1a | [Example 6.2](Statements.md#nonadditive-example) |
| Corollary 6.2 | [Corollary 6.7](Statements.md#renewed-comparison) |

The figures now use section numbers. The earlier Figures I.1, I.2 and I.3 are Figures 1.1, 8.1 and 8.2. Figures 2.1 and 7.1 show the two divisions and the contact network.

| Question | Proof source |
|---|---|
| What can be inferred from actuality? | [Existence](../lean/CfD/Existence.lean) |
| When do agreement and renewal give a reader? | [Profiles](../lean/CfD/Profiles.lean) and [CommonQuestions](../lean/CfD/CommonQuestions.lean) |
| How does agreement pass from the future to the past? | [Horizons](../lean/CfD/Horizons.lean), especially `matched_words`, `prediction_forces_recall` and `report_recalls` |
| Which histories admit a certificate? | [History](../lean/CfD/History.lean), [InfiniteHistory](../lean/CfD/InfiniteHistory.lean) and [Switching](../lean/CfD/Switching.lean) |
| How much linear information is needed? | [Reduction](../lean/CfD/Reduction.lean), [Minimum](../lean/CfD/Minimum.lean), [ReturnReading](../lean/CfD/ReturnReading.lean) and [ReadingCosts](../lean/CfD/ReadingCosts.lean) |
| When does the comparison force an exchange? | [Exchange](../lean/CfD/Exchange.lean) and [Nonadditive](../lean/CfD/Nonadditive.lean) |
| Which visits does the receiver record? | [ThreeResponses](../lean/CfD/ThreeResponses.lean), especially `different_attempt` and `preceding_change` |
| Which order and role survive the tests? | [Selection](../lean/CfD/Selection.lean) and [Circulation](../lean/CfD/Circulation.lean) |
| What does the same present allow? | [Network](../lean/CfD/Network.lean) and [Separation](../lean/CfD/Separation.lean) |

## How to read the hypotheses

**Theorem 2.7 and Corollary 8.4.** The comparison in `matched_words` can start at two different states. It requires equal lists of reported labels in the direction of traversal. A constant label retains only length. In that case `prediction_forces_recall` gives existence and uniqueness at one live start. The theorem `report_recalls` gives a single decoder on observation values. In [History](../lean/CfD/History.lean), `ReadsForms` tests liveness with a chosen predecessor. Calibration (1) makes this independent of the choice. The observed sequence includes silent attempts and the present form.

**Theorem 4.2.** The increment takes values in `ZMod 3`. A conflict at a live state gives both nonzero elements of that field. In the proof of `unique_of_recovers` this forces opposite answers to the same question.

**Theorem 5.5 and Proposition 8.3.** The theorem `minimum_for_held_forms` combines the least stop, the ordered test and calibration with three kernel conditions. Section 5.1 converts these to row spans and derives the general minimum ranks. For A/B and F/G, `minimum_ab` and `minimum_fg` prove both attainment and the lower bounds for every linear observation, with arbitrary decoding. Liveness is promised and the sign is hidden. The text identifies the least stops from the row identities and independence.

**Theorems 6.3–6.4.** [Support](../lean/CfD/Support.lean) takes lists of rows as input. In §6.1 each list consists of the increment rows for successive prefixes of one word. The formal test compares all matched live pairs. The text explains why a common renaming reduces a fixed live pair to $(0,1)$. In [Closure](../lean/CfD/Closure.lean), `from_records` assumes the two row identities, the linear restrictions, distinct outputs as functions and a witness that a delivery can differ from the partner. Section 6.2 obtains those inputs from the contact rules, independent exterior assignments and variation. The formal argument then derives independence from hidden coordinates.

**Section 7.** The short orders numbered 1 through 8 have Lean indices 0 through 7. The roles $\mathsf b,\mathsf c,\mathsf d$ have indices 0, 1 and 2 in the list of extra roles. The five forms are $(u,v,w,y,t)$, corresponding in order to the five arguments of the contact calculation. The final two were called $c,d$ in the previous review copy. [Presentation](../lean/CfD/Presentation.lean) connects printed digits to contacts. Lean classifies the supplied eight orders. Section 7.1 shows that they exhaust the least counts. [Renewal](../lean/CfD/Renewal.lean) proves the two-lap criterion and restoration at lap boundaries. Section 7.2 interprets the equality and counts the restricted assignments.

**Theorem 8.2.** The permitted pair is known. Its member can vary without report on every visit. In `CfD.Network`, compare `four_cases` with `origin_returns`, `conflicting_AC` and `conflicting_GD` to see the witnesses. The one-step question concerns the next attempted delivery. The results `ac_start` and `ac_third` in ReadingCosts check the example leading to Corollary 8.4.

## Reproducing the checks

Run `make examples` for the [exact finite calculations](../examples/checks.py). The script tests all ten divisions for each walk in §2.4. It reads the two matrices and the ten contact rows from the manuscript, checks arbitrary switching on the three-dimensional example and evaluates the trace on all 243 assignments. The new matrix examples illustrate Theorems 5.2 and 5.5. They are checked by finite calculation.

The script compares the printed words with the Lean codes, enumerates closed walks with the least counts and tests all 768 choices of a short-order menu and an extra role. It also reproduces the restricted counts, the four cases, all 972 certificate comparisons and both minimum ranks in §8. For each rank it enumerates differences between live inputs with opposite answers. A successful linear observation cannot have any such difference in its kernel.

Run `make lean-check` from the project root, then `python3 -B tools/statements.py`. The [index check](../tools/statements.py) uses the [editorial selection](selection.tsv) to compare the headings, types, owning modules, links and transitive axiom sets with Lean. After reviewing a deliberate change, pass `--write` to that command to regenerate the index. The choice of theorems supporting each claim remains an editorial judgement.

The [verification report](verification.json) records a separate kernel replay of the entire local development. This count includes definitions and generated declarations.

| Quantity | Count |
|---|---:|
| Source modules in this project | 31 |
| Modules checked including prerequisites | 31 |
| Logical declarations replayed including generated declarations | 640 |
| Repeated theorem entries with identical types and proofs | 0 |
| Isolated compiler evaluators outside the logical count | 0 |

[The inspection](../tools/Inspect.lean.in) obtains the direct references in types and terms and the transitive axiom dependencies from Lean. The allow-list consists of `propext`, `Classical.choice` and `Quot.sound`. [The driver](../tools/verify.py) requires an acyclic graph for the local logical declarations. It admits a compiler-generated partial evaluator only when its ordinary counterpart exists and no logical declaration refers to the evaluator. There are no such evaluators in this volume.

[Kernel replay](../tools/Replay.lean) starts without the book modules in the environment. It rejects new axioms, unsafe declarations and conflicting duplicate proofs. A successful replay establishes that the checked terms have their stated types under the declared assumptions. Deciding whether those types capture the intended questions, and whether a physical interpretation fits an experiment, remains a separate task.
