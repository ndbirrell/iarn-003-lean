# Proof evidence

Lean 4.37.0, Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a, Windows x86-64.

The library comes from the earlier two-paper project, which recorded replays on two Windows machines. The source hashes were checked against the archived review snapshot. The 360 library modules here retain their archived bytes. The original shared archive, private paths and unrelated later research are excluded.

For this release a new Solution.lean was compiled against the existing library. Audit.lean printed the axiom dependencies of 1,436 distinct named declarations. The 1,342 retained library reports match their earlier axiom sets. The 91 comparison statements and three supporting interface results are additional. No dependencies outside propext, Classical.choice and Quot.sound were reported. The count includes intermediate lemmas, related definitions and results that depend on one another.

For the 88 library statements, [Types.lean](../Types.lean) compared the full types against their earlier versions after translating the namespace. All matched structurally, including the implicit assumptions. This editorial test is distinct from proof checking.

The [companion project](https://github.com/ndbirrell/iarn-003-comparator) records statement comparison, default kernel replay and a deliberate mismatch. The six kernel reports in paranoid.json accepted the common export. These are additional checks of one proof, with no independent mathematical authorship implied.

No fresh independent Linux build or human attestation is claimed. The axioms check does not establish the physical model, the translation into Lean, each written derivation, citations or the global optimality of numerical searches.
