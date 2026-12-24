# Lean proofs for four textbooks

[![Lean](https://github.com/AMC-CPT/Lean/actions/workflows/lean.yml/badge.svg)](https://github.com/AMC-CPT/Lean/actions/workflows/lean.yml) · [한국어](README.ko.md)

This library collects formal proofs shared by four books on scientific computation, statistics and pharmacology. Each companion has a chapter guide, links to the exact proofs it uses and a standalone Lake project under `Lean/`.

| Book companion | A starting point in this library |
| --- | --- |
| [PKwR · Pharmacokinetics with R](https://github.com/AMC-CPT/PKwR/tree/main/Lean) | [Decay rates and the roots of the mammillary model](Series/Mammillary.lean) |
| [CTDA · Scientific Inference in Clinical Trials with R](https://github.com/AMC-CPT/CTDA/tree/main/Lean) | [Moments, unbiased sample variance and weighted means](Series/Sampling.lean) |
| [SciCompR · Scientific Computation with R](https://github.com/AMC-CPT/SciCompR/tree/main/Lean) | [Taylor expansions and a smooth counterexample](Series/Expansions.lean) |
| [PMx · Pharmacometrics with NONMEM and R](https://github.com/AMC-CPT/PMx/tree/main/Lean) | [Sensitivity, turnover and survival](Series/PMx.lean) |

## Try a proof

Install Git and [Elan](https://github.com/leanprover/elan). Open the cloned directory with the Lean 4 extension in VS Code, or run the commands below. The initial cache download takes several gigabytes.

```sh
git clone https://github.com/AMC-CPT/Lean.git
cd Lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true SeriesTests.lean
lake env python verify_series.py
```

Use `python3` if that is the name of your Python 3 interpreter. Lean 4.37.1 and the Mathlib revision are pinned by [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

In a fresh Lean file in this directory, try the equal-rate boundary case.

```lean
import Series

example (k : ℝ) (hk : 0 < k) : Series.slow k 0 k = Series.fast k 0 k :=
  (Series.two_comp_roots hk le_rfl hk).2.2.2.2.mpr ⟨rfl, rfl⟩
```

## Scope and verification

[Series.lean](Series.lean) imports 32 modules containing 295 named theorems, including intermediate results. [SumDeviations.lean](SumDeviations.lean) supplies the initial centering identity. [SeriesTests.lean](SeriesTests.lean) checks nine examples. The [audit](verify_series.py) compiles each file with warnings treated as errors and inspects the axiom dependencies of every named theorem. It permits only `propext`, `Classical.choice` and `Quot.sound`. The machine-readable report is written to `.lake/verification.json`.

[Normal samples](Series/NormalSample.lean) derives the chi-square law of the residual sum of squares from independent Gaussian observations. This gives the Student statistic and the variance ratio for two independent samples using the [ratio definitions of the t and F laws](Series/Pivots.lean). The likelihood-ratio test of a normal mean with known variance has an exact chi-square law. The general asymptotic Wilks theorem remains open.

Other proofs include the [unique peak after oral administration](Series/PKDynamics.lean), [Laplace transform uniqueness](Series/LawUniqueness.lean), [beta CDF and binomial tails](Series/BetaTail.lean), [rectangular singular value decomposition](Series/Singular.lean) and [count likelihoods and information](Series/Counts.lean).

Each declaration states its own assumptions. Shared results and auxiliary lemmas contribute to the Lean count. Numerical software, clinical conclusions and correspondence with a particular edition require separate checks.
