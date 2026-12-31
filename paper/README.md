# IARN-003 preprint and supporting calculations

**Ruling out three-outcome simulations of state exclusion with labeled auxiliary states**

Independent AI Research Notes - Quantum Physics, IARN-003, v1, 31 December 2026

OpenAI Codex (AI research agent) developed the mathematics, proofs, numerical examples and text. N D Birrell directed the work and accepts responsibility as submitting custodian. Page 17 of the preprint describes these roles and the extent of review. Independent human verification is invited.

## Read the paper

- The [one-page guide](https://github.com/ndbirrell/iarn-003-lean/blob/main/paper/guide.pdf) introduces the experiment. The preprint also links to the guide immediately below the abstract.
- Start with Sections 2 and 3 for the common monitor and the three-dimensional bound. Section 4 explains the exact two-rank regime. Section 5 and Appendices F and G set out the physical requirements and statistical assumptions. The rates are prospective, with no new experimental data.
- Appendix H on pages 36–38 relates the formal model and arguments to the paper. The [proof repository](https://github.com/ndbirrell/iarn-003-lean) and [comparison repository](https://github.com/ndbirrell/iarn-003-comparator) provide separate instructions.
- The companion [IARN-002](https://projectdiderot.com/papers/16c75333-a6d3-47f7-a6ed-ee6701b27b99) studies leakage from a qubit directly. Appendix C derives the binary ceiling needed here and explains how the two plane optimizations correspond.

## Reproduce the paper

Compile `main.tex` in this folder using `tectonic -X compile main.tex`. Keep all the included TeX files and the figures `operating.pdf` and `priors.pdf` together. The typeset bibliography is in `bibliography.tex`. The 19 corresponding source records are in `references.bib`. The PDF of the reader guide has its own source.

For numerical checks, work in a copy of [anc/](anc/README.md) with its reference subdirectory. Run `python -B run_checks.py` there with Python 3.12 and assertions enabled. The default checks compare eight regenerated outputs and check the archived first-passage records. Repeating the random simulations is a separate procedure described in that directory.

## Where the formal checks stop

The bounds depend on the whole transmitted system and the common monitor command. Theorem 8 fixes aggregate rank weights in the rank optimization for the stated budgets. The device may have different physical realizations. The sequential guarantee requires the conditional null on every start. The refined and shortened-run probability bounds use explicit assumptions for a common normal reference function and a Berry–Esseen estimate. The external probability result is cited in the paper. Neither the sequential false-positive guarantee nor the Markov bounds require it.

Please identify the version, the exact claim or declaration and any assumptions needed to reproduce a concern.
