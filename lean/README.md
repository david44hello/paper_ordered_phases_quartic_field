<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

All three main theorems of the paper are proved, given results from the literature (listed below, zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked the proofs with the stated hypotheses. | Passed |
| nanoda | An independent checker accepted an export of the three theorems and four additional results. | Passed |
| Comparator | The three proved theorems match the stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_ordered_phases_quartic_field/
<!-- LIVE-LINKS-END -->

# Below Critical Mass, the 3D Quartic Quantum Field Allows Only Two Locally Normal Pure Phases

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_ordered_phases_quartic_field).

No step of the paper's own argument is among the hypotheses. The hypotheses are results of other papers and two packages of classical facts. The [guide](WHAT_TO_READ.md) lists them with their sources and says where the Lean proof takes another route than the printed one.

All three statements concern positive quartic coupling and zero external field. Mass means the real renormalized mass parameter μ of Section 1, in the same convention as [Model.lean](QuarticField/Model.lean). The field laws are represented by their values on smooth test functions. Each statement uses a common specification satisfying the assumed trace laws of Goel. The package does not construct that specification. The constants in Theorem 25.1 are uniform over all specifications satisfying the inputs at the same model parameters.

| Statement | Conclusion in Lean | Assumptions |
| --- | --- | --- |
| Theorem 1.1 | Below critical mass every locally normal Gibbs state is a unique mixture of the two ordered states and is invariant under every Euclidean isometry. | Results of Goel, Zhao, Peroni and Weber, the thermal inputs and the classical inputs below |
| Theorem 3.1 | At every real mass the translation-invariant locally normal Gibbs states are precisely the mixtures of the two ordered states. Those states coincide at and above critical mass. | Results of Goel. Below critical mass the proof also uses the single-site cut estimate and fixed-distance comparison of Goel and the periodic estimates of Goel and Zhao. The library proves the surface comparison in Lemma 3.2 from Goel's inputs. |
| Theorem 25.1 | At every real mass both finite-ball estimates below hold for laws satisfying `Interior`. | Results of Goel, Peroni and Weber, the thermal inputs and the classical inputs below |

## What is assumed

The cited results of Goel, Zhao, Peroni and Weber, and Ding, Song and Sun, Gaussian hypercontractivity and the two packages of classical facts are external results. The theorems take them as explicit hypotheses, and these external inputs are not proved here.

For Theorems 1.1 and 25.1, `Thermal.Laws` assumes Zhao's finite-graph prediction estimate (A.4), the signed-field covariance comparison of Ding, Song and Sun (Corollary 1.3 and Remark 1.5) and Gaussian hypercontractivity through degree four. The classical inputs are `CylinderData.Elliptic`, the Green function of 1 − Δ on ℝ × S² with its expansion in spherical harmonics at every radius R ≥ 1, and `ScaleEvolution.Calculus`, Wiener measure with the Itô formula and the change of drift for Gaussian clocks. There are no added axiom declarations. Lean proves the uniform thermal bound for the ring integrals and their identification with the operator traces from these inputs.

## The estimates of Theorem 25.1

The constants C and r₀ are at least one. The condition `Interior` includes local normality on strictly interior charts, compatibility with the common trace on interior collars (`ChartTrace`) and the conditional equations in strictly interior balls with their open exterior taken inside the outer ball of radius H. Under `Goel`, [interior_iff_local](Ordered.lean) proves that local normality and the conditional equations evaluated at the local trace suffice. The trace is fixed using the greatest state, and its compatibility with the reference laws follows from local absolute continuity. A test satisfying `SmoothLocal P r F` is bounded, measurable on a concentric ball of some radius u strictly below r and smooth under small motions on a realization of the law, with uniform first and second derivative bounds. The [guide](WHAT_TO_READ.md) describes these conditions in detail.

* For any law P satisfying `Interior` on the ball of radius H, any unit direction, r ≥ r₀, H ≥ 64r and test F satisfying `SmoothLocal P r F`, the square of the mean directional translation derivative is at most C times the variance divided by log(H/r).
* For a law satisfying `Interior` on the ball of radius H, r > 0, a translation of length d, s = max(r₀, r + d + 1) and H ≥ 64s, the total variation distance (supremum over events) between the restrictions of the law and its translate to the ball of radius r is at most C d divided by the square root of log(H/s).

The comparison statements are in [RegistryChallenge.lean](RegistryChallenge.lean), which imports only Mathlib and includes the finite Gibbs normalization dependency (`LatticeGibbs.Quartic.isProbabilityMeasure_gibbsMeasure`) alongside the three main theorems. They have intentionally open proof bodies for Lake Comparator. The proofs in [Ordered/Paper/Statements.lean](Ordered/Paper/Statements.lean) and their dependencies do not import that file. All outside results are hypotheses. Printing a theorem's axioms does not discharge its hypotheses.

## How to check the proofs

Install Lean with [elan](https://github.com/leanprover/elan). From this folder run

```sh
lake exe cache get
lake build
lake env lean PrintAxioms.lean
lake comparator
```

The first two commands prepare Mathlib and build the proof library. The third should list the three statements and report the axioms of these and the four additional results in `Ordered.lean`, with only Lean's three standard axioms. The fourth compares the statements in the two modules specified in [comparator.json](comparator.json).

Copyright (C) Dave Goel 2026–now. The new Lean work and documentation in this snapshot are licensed under [CC BY-NC-SA 4.0](../LICENSE).

Earlier material under Apache-2.0 retains its terms. See [NOTICE](../NOTICE) for the files in `QuarticField` and the portions adapted in `Ordered/Proofs`.
