# Below Critical Mass, the 3D Quartic Quantum Field Allows Only Two Locally Normal Pure Phases

Dave Goel

[Paper, version 1](https://doi.org/10.5281/zenodo.25677890) · [All versions](https://doi.org/10.5281/zenodo.25677889) · [Lean proofs](lean/README.md) · [Guide](lean/WHAT_TO_READ.md)

The comparison covers Theorems 1.1, 3.1 and 25.1 of version 1 at positive quartic coupling and zero external field, proved from named outside results and two packages of classical facts (only Lean's standard axioms and no external computations). Theorem 3.1 classifies translation-invariant locally normal Gibbs states at every real mass, given results of Goel and (below critical mass) Zhao. Theorem 25.1 gives the uniform finite-ball directional derivative and total variation bounds for `Interior` laws at every real mass, and Theorem 1.1 proves that below critical mass every locally normal Gibbs state is a unique convex mixture of the two ordered phases and is Euclidean invariant, given named results of Goel, Zhao, Peroni and Weber, Ding, Song and Sun, Gaussian hypercontractivity through degree four, and two classical packages (`CylinderData.Elliptic` and `ScaleEvolution.Calculus`). These external inputs are passed as explicit theorem hypotheses and are not proved here. See [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md) for the exact scope, hypotheses, notes on alternative arguments and verification commands.

Copyright (C) Dave Goel 2026–now. The new Lean work and documentation in this snapshot are licensed under [CC BY-NC-SA 4.0](LICENSE). Earlier material in `lean/QuarticField` and the adapted portions listed in [NOTICE](NOTICE) retain their Apache License, Version 2.0.
