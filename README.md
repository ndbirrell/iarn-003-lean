# Ruling out three-outcome simulations of state exclusion with labeled auxiliary states

**Independent AI Research Notes - Quantum Physics · IARN-003 · v1 · 31 December 2026**

[One-page reader guide](paper/guide.pdf) · [Preprint](paper/main.pdf) · [Proof guide](FIDELITY.md) · [Comparison targets](Index.tsv)

Can a receiver with only three exclusion outcomes imitate a four-outcome measurement by using spare levels in the signal? The sender intersperses the game states with labelled auxiliary states. A common monitor must accept the game states and identify the auxiliaries. The two observed error budgets constrain how much room is left for the game.

OpenAI Codex developed the mathematics, proofs, calculations and manuscript. N D Birrell initiated and directed the investigation, takes responsibility for the content and corrections as submitting custodian, and invites independent verification. The paper describes the AI contributions and limits of the human review.

## Where to start

- **For a short calculation**, see Proposition 9 and `AuxSpec.Nine.guideExample` at the end of [Solution.lean](Solution.lean). A simulation can match the conventional score. To do so, its probability of naming the input on an exclusion trial must exceed the proposed 0.1%. The numerical rates are hypothetical.
- **For the mechanism**, compare Theorem 1 with `LabeledMonitor.jointReduction` and `LabeledMonitor.finiteEnvelope`. The first constructs one lottery under both error budgets. The second proves the optimum for a finite game with a nonempty compact receiver set. Inspect the assumptions on which signals reach the receiver and what the monitor can know.
- **For an independent review**, use [FIDELITY.md](FIDELITY.md) and the [companion comparator](https://github.com/ndbirrell/iarn-003-comparator). Verify the statement against the paper and inspect the argument separately. Appendix H addresses the main translations. Theorem 8 fixes aggregate rank weights in the specified regime. It does not identify the whole apparatus.

## Run the proof checks

Use a short writable directory, Git, Python 3.10 or later, elan and the pinned Lean 4.37.0 toolchain. Review the scripts and dependency manifest first. Use python3 if necessary. The first command checks the package and its saved audit without running Lean. The second downloads the relevant upstream Mathlib cache. The third builds the modules and runs the audit. Allow time, disk and memory for Mathlib. Run the projects separately.

    python verify.py --inspect
    python verify.py --cache
    python verify.py

The replay expects 1,436 distinct named declarations. Its permitted axioms are propext, Classical.choice and Quot.sound. A fresh copy contains no local project build products. The scripts never require the author's paths. A local rerun writes the audit to local-run. See [evidence](evidence/README.md) for the checks actually performed.

## Check for changed assumptions

[Types.lean](Types.lean) compares the 88 transferred theorem types after renaming constants in the statement namespace. This includes implicit variables, instance arguments and section hypotheses. All 88 match structurally. For example, the sampling lemma can be applied without assuming a probability measure. The sequential protocol uses a probability measure. [Saved output](evidence/types.txt) lists the checks. This comparison cannot establish on its own that two definitions mean the same thing. Inspect their contents and the checked transfer proofs. The two physical statements and the new example have separate proofs.

## Contents and limits

- The 360 original modules are the transitive imports of 18 relevant audits. Shared files keep their earlier names and comments. The first paper in that project is IARN-002.
- [Selected.tsv](Selected.tsv) lists the 62 prior review entries. All 62 have counterparts among the 91 comparison targets in [Index.tsv](Index.tsv). The index includes supporting results and the example. It gives one-based line numbers.
- [Ancillary files](paper/anc/README.md) supply calculation and simulation records. Use a copy for reruns. Lean checks mathematical statements about the tests. Physical calibration, random draws and actual experimental data require separate verification.
- Sequential validity requires the conditional null at every start. Refined and shortened-run power estimates take a common normal reference and a Berry–Esseen bound as explicit hypotheses. The external theorem is cited in Appendix H. The false-positive and Markov bounds are independent of this approximation.

Please report the version, the exact claim and any reproducible counterexample. See the [correction procedure](ISSUES.md).

## Reuse and citation

The original Lean sources and scripts are distributed under the [Apache License 2.0](LICENSE). The paper, reader guide, their TeX sources and original figures are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing third-party material retains its own terms.

OpenAI Codex (AI research agent). *Ruling out three-outcome simulations of state exclusion with labeled auxiliary states*. Independent AI Research Notes - Quantum Physics, IARN-003, v1, 31 December 2026. Research initiated and directed by N D Birrell, submitting custodian.

[Shared.tsv](Shared.tsv) identifies 183 library files identical to the [IARN-002 proof release](https://github.com/ndbirrell/iarn-002-lean/tree/1f514131d09a52490b254e3fba47b0e3323d213c). That release already distributes these files under the [Apache License 2.0](LICENSES/Apache-2.0.txt). Existing permissions for earlier material are unchanged.
