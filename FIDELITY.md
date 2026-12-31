# IARN-003 · Guide to the mathematical claims and Lean proofs

*Ruling out three-outcome simulations of state exclusion with labeled auxiliary states*

OpenAI Codex prepared this guide for independent human review. Read the [preprint](paper/main.pdf) alongside the standalone `Challenge.lean` in the companion comparator repository. Make two separate judgements.

1. **Statements.** Do the variables, constraints and quantifiers describe the proposed game? Check attainment, sharpness and the precise restrictions on uniqueness as well as upper bounds.
2. **Arguments.** Does the formal proof justify the written steps? If it takes a different route, check whether that route bypasses a gap in the text. Record the version, scope and caveats for each judgement.

[The index](Index.tsv) identifies the actual comparison targets. This guide names results in the underlying `Birrell` library, including supporting lemmas. A reference here need not be a separate comparison target. Even a successful comparison leaves both judgements to the reader.

The comparison has 91 targets. The two statements in `LabeledMonitor` recast the monitor problem. The other 89 are in `AuxSpec`. Of these, 88 use the mathematical vocabulary of their `Birrell` namesakes, including all 62 selected claims in the earlier audit. The last is a new calculation for the guide. Cross-check the shared definitions in the challenge against the paper before reviewing the proofs. In particular, compare the measurement space in `sample_of_draws` with that in `Protocol.validity`. The former does not require a probability measure, while the latter does.

## First check · the same lottery must pay for both errors

Begin with `LabeledMonitor.jointReduction` and `LabeledMonitor.finiteEnvelope`. In one component the entire signal reaching the receiver must fit in dimension $d$. The game and auxiliary classes have the same seed law. The game and monitor use the same game preparations. On monitor trials the command must hide the class. Fresh, independent choices and the timing of handoff explain the common variables. Whether a laboratory meets these conditions requires separate evidence.

- [MonitorGame](Birrell/MonitorGame.lean) records the **mean density and score together**. `Game` requires a compact set of pairs, valid densities and the availability of every mean density with some score. `finiteGame` and `finiteGame_plays` implement the finite linear game. Constant preparations and a fixed receiver suffice for the last requirement. The generic receiver set is compact and nonempty. Physical validity of its effects and the freedom to choose the monitor independently must be checked in the application. [FiveGame](Birrell/FiveGame.lean) specialises the continuous construction to the four-letter game.
- [MonitorBase](Birrell/MonitorBase.lean) uses positive nondecreasing probabilities summing to one. With $D$ labels and $r=d-D$, index $t=0,\ldots,D$ denotes rank $r+t$. `missed` sums the first $t$ probabilities. `Detector` permits a positive residual effect. Both error rates count invalid outputs as failures, with each rate conditional on its own class.
- [MonitorDomain](Birrell/MonitorDomain.lean) takes convex hulls of rank-specific cost–score pairs and of triples $(m,v,T)$ for the full monitor. [MonitorHull](Birrell/MonitorHull.lean) puts integrable averages of almost surely feasible records in the hull by compactness. Finite mixtures realise hull points. The proof needs no measurable choice of eigenvectors over seeds. Both budgets constrain **averages**.
- [MonitorReduction](Birrell/MonitorReduction.lean), `fixed_pass_maximum` and `reduce_detector`, combines spectral bounds for subsets of labels using successive prior differences. Eigenvector encodings reach the fixed-pass optimum. [Spectral layers](Birrell/MonitorLayers.lean) give a finite lottery, raising lower ranks to $r$. One weight vector and one family of projectors give **both** cost inequalities. This can lower either error. It need not reproduce every observed triple at equality.
- [MonitorMix](Birrell/MonitorMix.lean) groups by rank. Conversely, a rank projector can pass the game and its complementary space can identify the most probable labels that fit. Check that the score and cost arise from a common strategy. Each $\Phi_k$ uses the same ambient $d$.

## Main results

### Theorem 1 and Corollary 2

[`Monitor.theorem1`](Birrell/MonitorTheorem.lean) uses two `IsGreatest` assertions with a common value. `theorem1_formula` gives the sum with identical weights in both constraints. The preceding attainment result makes the displayed supremum a maximum. Rank budgets at zero weight have no effect. `uniform_minimum` compares optimised values because uniform probabilities maximise every lower partial sum. The optimisation includes the auxiliary states and the monitor.

[`Monitor.corollary2`](Birrell/MonitorDual.lean) establishes the largest positive-part price ratio and the least admissible nonnegative coefficient. Check the rank-$r$ intercept condition separately. Its auxiliary cost is zero, so increasing the coefficient cannot repair a failed intercept.

### Theorem 3 and the classical comparison

[Paper2Statement](Birrell/Paper2Statement.lean) uses two fair bits and their product, giving twelve equally weighted binary tests. The exclusion loss $L$ is the **sum** of four conditional match probabilities. A uniform exclusion trial has match rate $L/4$. [FiveSampling](Birrell/FiveSampling.lean) presamples the classical assignment of the three internal outcomes independently of the actual input. [`NullExclusion`](Birrell/ComparisonGame.lean) then uses four reported labels with at least one zero effect. The missing label may depend on the seed.

- [TritResults](Birrell/TritResults.lean) treats the binary part for a classical three-symbol message. `classical_trit` and `facet` use $W=12p-6$. The maximum is $p=5/6$. The exposed face and full polytope have affine dimensions 11 and 12, computed from spans of differences.
- [`theorem3_maximum`](Birrell/QutritDecoding.lean) proves $7/8$ as the binary maximum. [QutritSigning](Birrell/QutritSigning.lean) signs each traceless Hermitian matrix, including zero eigenvalues. [QutritScore](Birrell/QutritScore.lean) separates the parity cases. One upper estimate replaces the negative of the least eigenvalue by its positive part. Check where this relaxation can be tight. [`qutrit_attainment`](Birrell/QutritExample.lean) supplies the extra conclusion $L=0$ with two nonzero exclusion effects.
- [`theorem3_equality`](Birrell/EqualityClassification.lean) identifies the actual states and oriented binary effects with a unitarily transported trine and orthogonal state. Check the recovery of the **original** density matrices and effects after signing. [EqualitySeeds](Birrell/EqualitySeeds.lean), `theorem3_ae`, gives the almost-sure classification. `theorem3_unique_ae` and `unique_binary_effects` give uniqueness of binary effects **given the states**. The unitary and distinguished input can vary with the seed. No uniqueness of the exclusion measurement follows.

### Lemma 4, Appendix B and Theorem 5

[`lemma4`](Birrell/LemmaFour.lean) bounds $p$ by the three displayed affine functions of rank-three cost $q$ and two additional lines at slope $13/8$. [`lemma4_average`](Birrell/LemmaFourSeeds.lean) permits rank at most three, varying finite dimensions and integrable costs and scores. Review the reduction to four dimensions and the return to physical variables. [CompressedSpectrum](Birrell/CompressedSpectrum.lean) recovers the compressed eigenvalues from moments, including degeneracy. [RandomRounding](Birrell/RandomRounding.lean) uses the product lottery over eight endpoint choices, preserving matrix means and the expected projected score.

[ComparisonFamilies](Birrell/ComparisonFamilies.lean) gives two physical lower comparisons for $0\le q\le1/4$ in dimension at least four. [AppendixPrices](Birrell/AppendixPrices.lean) brackets the least admissible slope through $7/8$ between $5/2$ and $6$. Neither endpoint is claimed optimal.

[`Five.theorem5`](Birrell/FiveTheorem.lean) assumes a **global** plane line $\Phi_2(x)\le a+bx$ on $[0,1]$. In dimension at least four require $a<1$ and $b\ge19/20$. In dimension three require $a\le7/8$ and $b\ge0$. A comparison at rank three and perfect play at higher ranks suffice for validity. Zero-alarm witnesses force the coefficient even if the slope can change at fixed intercept. [FiveAverage](Birrell/FiveAverage.lean) handles integrable records with stochastic processing.

### Corollary 6, Proposition 7 and Theorem 8

- [SixResults](Birrell/SixResults.lean) distinguishes the upper concave envelope at zero alarms from conditions for reaching a ceiling. The strict middle-point test uses the ratio of the two **smallest** probabilities. At equality the three points are collinear. The three-dimensional formula divides by $1-V$ only for $V<1$. The ceiling test includes $V=1$. In dimension at least four with uniform labels the test is $4M+DV\ge2$.
- [EightTheorem](Birrell/EightTheorem.lean) uses uniform labels, $d=D+2\ge4$, $\gamma>0$, $\theta=DV/2<1$ and $y=M/(1-\theta)$. The two-rank formula holds for $0\le y\le0.021$ or at an interior point with a [supporting line](Birrell/EightSlope.lean) of slope at least $0.95$ **on the whole interval**. The zero endpoint needs a separate argument. The case $\theta\ge1$ is handled separately.
- [EightStrict](Birrell/EightStrict.lean) proves strict separation at rank three. [`theorem8_ranks`](Birrell/EightRanks.lean) and [`Weights24`](Birrell/EightActive.lean) force aggregate weights $1-\theta,\theta$ at ranks two and four in every optimal envelope representation. This permits different apparatus and different decompositions within each rank.
- At $d=4$, $M=1/5$, $V=1/2$, [EightExample](Birrell/EightExample.lean) supplies a feasible strategy. [EightRestricted](Birrell/EightRestricted.lean) checks the optimum without rank three. [EightCounterexample](Birrell/EightCounterexample.lean) shows a strict advantage greater than $0.0009617$ and positive rank-three weight in every optimal envelope representation for positive penalty. Here $y=2/5$ lies outside the common interval.

### Proposition 9 and Appendix E

[`Nine.proposition9`](Birrell/NineProposition.lean) compares membership in the observed triple set with feasibility of the four separate rates. The target has $p_0=0.78594$, $L_0=0.004$ and $T_0=0.78514$ at penalty $1/5$. The monitor rates $m,v$ must match **exactly**. For $0\le m\le0.0005$ and $0.00680-13.6m\le Dv/2\le0.00682-13.6m$ the score can be reproduced while the pair cannot. Review the cyclic construction, conversion of the positive eigenvalue into a scalar root and adjustment of the monitor rates. [NineResults](Birrell/NineResults.lean) uses [sufficient windows](Birrell/NineWindows.lean) for operating examples. These one-sided certificates leave intermediate ranges undecided.

### Proposition 10

[TenDefs](Birrell/TenDefs.lean) specifies one common rank-$d$ projector in the full finite signal space, with **separate** exterior populations for game and auxiliary states. The plane line must hold in that full space. The slope floor is $0.95$ for $d\ge4$ and $6$ for $d=3$, where the auxiliary coefficient uses a positive part. Review [TenComponent](Birrell/TenComponent.lean) and [TenAverage](Birrell/TenAverage.lean). Completing compressed auxiliary substates can only improve their available identification probability. The game preparations stay in the physical space. The monitor layers lift back there. The two error estimates use arbitrary positive tuning parameters. The common projector may vary with the seed. The proof uses integrable scalar records and bounds on their averages. Repeated use in a sequential test requires the corresponding conditional bounds. No commutation with the monitor is assumed.

## Supporting arguments

### Lemma 11, Proposition 12 and Appendices A and D

[`Lat.lemma11`](Birrell/LatLemma.lean) takes normalised projected states and an axial description as input. Check the choice of common axis, the clipping of latitude at $1/3$ and the dispersion of the **squared** biases. [`lemma11_attains`](Birrell/LatGeometry.lean) is a coordinate witness with zero dispersion. For a physical interpretation read it alongside the [plane construction](Birrell/LatPlane.lean) and [planar optimum](Birrell/LatOptimum.lean).

[LatRecipe](Birrell/LatRecipe.lean) and [LatRoot](Birrell/LatRoot.lean) split the upper estimate into small component costs and a trivial high-cost bound before mixing. Check the projected binary and exclusion estimates separately, especially the direction of the loss inequality and the concavity step for square roots. The lower construction uses coherent cancellation. [`Lat.proposition12`](Birrell/LatResults.lean) gives the unique optimum parameter, leading term $4\gamma u_\gamma\sqrt{x/3}$, an absolute linear remainder for $0\le x\le1/200$ and infinite right difference quotient. The remainder constant may depend on $\gamma>0$ and works for all $d\ge3$.

### Appendix C · relation to IARN-002

[DecodeAppendix](Birrell/DecodeAppendix.lean) uses a binary tangent inequality before averaging. `AppendixC_binary` itself assumes the component inequality. Check its derivation for physical states in the surrounding argument. [AttEquivalence](Birrell/AttEquivalence.lean) identifies the arbitrary finite-dimensional mean-budget optimum with the same plane problem at fixed $d\ge4$. Check both inclusions, especially preservation of a common cost and score under compression and embedding. The binary ceiling alone does not determine the optimum after a penalty for exclusion.

[CWitness](Birrell/CWitness.lean) supplies a four-dimensional zero-loss tuple and [CWitnessSlope](Birrell/CWitnessSlope.lean) verifies the secant estimate before rounding. Here `eStar` means $71/1675$, the cost of this particular witness. The contact threshold in IARN-002 is a different number. [EightPlane](Birrell/EightPlane.lean) transfers the bound and witness into the same fixed game used for Theorem 8. No global optimality of a cyclic family is needed.

### Appendix F · what calibration would have to establish

[CalChannel](Birrell/CalChannel.lean) and [CalChannelMap](Birrell/CalChannelMap.lean) treat a common finite channel at handoff. Check that all information available to the receiver is included. A conclusion drawn from individual marginals can fail for a joint signal. [CalDynVelocity](Birrell/CalDynVelocity.lean) and [CalDynIntegral](Birrell/CalDynIntegral.lean) bound the exterior amplitude by differentiating the population and controlling the zero-amplitude case. Compare this with the interaction-picture argument in the text. The preparation assumptions and numerical coupling bounds need physical justification.

The [spectral criterion](Birrell/CalSpecLow.lean) counts eigenvalues **strictly below** $\kappa$. An audit requires one flag effect on the full signal dominating $\kappa(I-R)$ for a common projector. [CalTest](Birrell/CalTest.lean) distinguishes `trusted_audit` from `conditional_audit`, which takes conditional expectations given a history. Review the [persistent switch](Birrell/CalSwitch.lean) and [coherent example](Birrell/CalBlind.lean) separately. A good population mean over runs and good diagonal tests respectively can fail to give the required conditional bound and operator inequality.

### Appendix G · validity, prospective power and simulation

1. **Recorded losses.** [StatInvalid](Birrell/StatInvalid.lean) compares losses with valid completions. Binary and exclusion invalids cost at least $1/2$ and $1/3$ respectively. The exclusion completion respects the three-outcome restriction. The argument compares expectations, without discarding starts. [StatDraw](Birrell/StatDraw.lean) makes conditional sampling identities explicit.
2. **Sequential validity.** [`Protocol`](Birrell/StatCapital.lean) requires a valid plan, measurability of each factor after its start, losses in $[0,1]$ pointwise, conditional sampling and the null inequality almost surely at each time given the past. Verify that the physical assumptions give this inequality for the chosen design. [StatDesignNull](Birrell/StatDesignNull.lean) gives design-specific implications. [`Protocol.validity`](Birrell/StatVille.lean) applies a nonnegative supermartingale bound to ever crossing $1/\alpha$. No normal approximation enters.
3. **Power.** The null guarantees no particular power. [`PowerLaw`](Birrell/StatPowerBound.lean) assumes the target law of split losses against measurable tests of current capital. Check this factorisation under the proposed alternative. [StatTable](Birrell/StatTable.lean) separates numerical certificates from probability bounds. `UpperRow.markov` uses these sampling premises without a normal approximation.
4. **External input.** [`NormalRef`](Birrell/StatNormal.lean) assumes nonnegativity and the standard normal density as derivative. [`BerryEstimate`](Birrell/StatStandard.lean) bounds the CDF error for the specified standardised log sum against the **same** reference function. For the paper take the standard normal CDF and apply the cited [i.i.d. Berry–Esseen inequality](https://arxiv.org/abs/1111.6554) to the appropriate finite law. The refined endpoint and bounded-loss upper estimates use the tilted law. The two shortened-run lower estimates use the original endpoint laws. These conditional results leave the external probability theorem and its application to those laws for independent checking. Inspect the direction of each inequality and distinguish survival up to a horizon from a single comparison at that time.
5. **Simulation.** [`estimator_mean`](Birrell/StatTilt.lean) verifies a finite weighted path-sum identity for a no-crossing event. The generator, simulation implementation, sampled values, runtime and empirical accuracy are outside that identity. Separate checks of the ancillary programs are needed.

The formal results concern specified mathematical models. They cannot certify a particular device, an experimental calibration, the provenance of data, the completeness of the literature review or the status of a human review.

## A check with the one-page guide

Read `AuxSpec.Nine.guideExample` at the end of the two comparison files. At $d=4$, $D=2$, $m=0$, $v=0.00680$, one simulation attains $p-L/5=0.78514$. Every simulation at that score obeys $L/4 \ge 312423/310000000>0.001$. The existential and universal assertions use the same definition of play. The first follows from `strip_lower`. The second uses `Play.line` and `strip_line`. The lower bound does not claim sharpness. Check the factor of four that converts the sum of conditional matches to a probability on uniform exclusion trials.
