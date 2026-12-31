# Reproducing the labelled-auxiliary calculations

Keep this folder and its `reference/` subfolder together. All the inputs are local. From a terminal in this folder run

```text
python run_checks.py
```

Use Python 3.12 with assertions enabled. The reference environment used Python 3.12.16 on Windows. The default command uses only the standard library. It runs both scalar implementations, compares all eight range rows and the overlapping power calculations, and compares eight generated outputs with their saved versions. It checks the metadata and rescaling of the archived Monte Carlo records. It does not regenerate random paths.

To save a fresh set of the eight outputs, run `python run_checks.py --export regenerated` with a new directory name. The script needs write access here for a temporary directory. Leave the reference files in place.

## Finding the arithmetic

- `checks.py` uses fractions and outward square roots. It reproduces the original plane constants, cyclic strategies, rank-three example beating the rank-two and rank-four mixture, and baseline designs. See `reference/results.json`.
- `comparison.py` checks two polynomial reductions in the binary ceiling, the zero-cost scores and the transition in the prior ratio. It brackets the optimizing latitude by the derivative sign and uses concavity to bound the maximum. The zero-cost binary ceiling is 0.78867513, the success at latitude zero is 0.77950850 and the optimized penalized score at penalty 1/5 is 0.78367054. See `reference/comparison.json`.
- `verify_new.py` checks the quartics by Taylor expansion and an exact remainder bound. It checks the plane constants, cyclic witnesses, supporting lines, continuous strip, and conservative power bounds. The latter use an exponential upper estimate and the lower bound 3.14 for π. Running this module directly writes `new_ranges.csv` and `power_bounds.json` in the working directory.
- `referee.py` independently reconstructs the inequalities with `enclose.py` and `spec.py`. It uses Bernstein coefficients on eleven subintervals, rational cubic bisection for cyclic scores, and directed arithmetic with endpoints in units of 10⁻⁴². It also checks the calibration counterexamples and lower bounds on misses at 60% of the baseline horizons. See `reference/independent.json`. The field `published_conservative` denotes the looser fractional-loss calculation.

These checks certify finite comparisons under the formulas in the manuscript. A reader must still verify the reductions, the hypotheses of the probability inequalities and the physical assumptions. In particular, a strict three-dimensional signal space has zero leakage beyond rank three. Its sharp auxiliary coefficient is 7/8 − a for a ≤ 7/8 whenever the plane bound holds. For a rank-three intended subspace in a larger space, the same coefficient here uses a plane bound in the actual space and b ≥ 6 before accounting for exterior population. The coefficient must remain nonnegative when using an upper bound on auxiliary error. The alternative audit needs a common effect with the stated operator lower bound and conditional control given the past.

## Table inputs in reference/

| File | Reading the values |
| --- | --- |
| new_ranges.csv | Probabilities as fractions of one. Multiply m by 10⁶ for parts per million. The next three columns are values of θ = Dv/2. An empty field means no exclusion claim. The remaining columns give the cyclic parameters and rounded scores, upper bounds and losses. The three cutoffs are sufficient, with no claim of sharpness. |
| designs.csv | Exact fractions, one row per branch, including baseline, revised and audit inputs. N is the default horizon. G0 and G1 are the factors at loss zero and one. Use a text editor or import as text to preserve fractions. |
| bounds.csv | Upper endpoints for the moment, endpoint-loss and general fractional-loss miss bounds. These use direct powers of K and an enclosure of π. The conservative calculation in power_bounds.json can give slightly larger bounds. |
| passage.csv | Archived estimates for the first crossing test, in probability units and per 10,000 runs. Each se is the Monte Carlo standard error in the corresponding units. |

Keys orig3 and orig8 denote the baseline designs. Keys new3 and new8 denote the revised designs with the same alternative branch means. Key audit3 adds two trusted audit branches. N counts trial starts. All power and miss comparisons use the specified independent alternatives. The endpoint calculation uses binary losses, while the general bound allows losses in [0, 1]. The simulations use binary losses.

## Optional numerical checks

```text
python -m pip install -r requirements.txt
python run_checks.py --numerical
```

The reference used NumPy 2.3.5. This option adds explicit matrix examples and seeded tests in `matrix_checks.py`, `matrix_new.py` and `challenges.py`. Compare the last two with `reference/matrix_output.txt` and `reference/challenge_results.json`. Floating-point eigensolvers and nonconvex searches can give different last digits and local optima. The searches and random tuple tests can expose errors. They do not prove universal inequalities or optimality.

## Independent first-passage simulations

With NumPy installed, run these separately. Full runs may take several minutes.

```text
python passage.py
python passage.py --longer --paths 8000
```

Compare the seven 12,000-path records with `reference/passage_results.txt` and the two longer 8,000-path records with `reference/longer_results.txt`. Each JSON line includes the seed, tilt, horizon, estimate and standard error. For a quick execution test use `--paths 200` on either command.

The program draws from an exponentially tilted law, groups steps only when the maximum increment precludes an earlier crossing, and reweights surviving paths at the horizon. The count shifted_misses belongs to the tilted law. Use miss for the estimated original probability. Floating-point effects can change the simulated paths across environments. The estimates concern hypothetical alternatives. Standard errors quantify Monte Carlo noise only.

## Figures

From a copy of anc/ run python figures.py with ReportLab installed. This regenerates the two plots in that copy. The typeset paper uses the PDFs one level above. Supporting derivations are in the appendices to the manuscript.
