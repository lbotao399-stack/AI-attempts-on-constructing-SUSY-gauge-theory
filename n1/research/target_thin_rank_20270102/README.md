# Dimension of the common kernel of separated field measurements

[The dimension theorem](TargetThinRank/Equality.lean) derives the equality in [Schedule field equations (15)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md#3-null-fields) for a registered family of measurements. It also provides linear isomorphisms from the limiting kernel to the actual finite-grid planes, arbitrarily close to inclusion. The cutoff limit is taken first.

* [The integral criterion](TargetThinRank/Residual.lean) tests a proposed lower bound on the dimension. At a given grid one plane must pass the two integral tests for **every** observation in a finite list. A different plane for each observation would invalidate this step.
* [The lattice estimate](TargetThinRank/Lattice.lean) obtains the lower bound from a triangular family, a vanishing error in its effective columns, and estimates on the original integrals. [The short-distance comparison](TargetThinRank/Upper.lean) obtains the upper bound and the direction test from vacuum and product limits on a fixed basis.
* [The additional-observation theorem](TargetThinRank/Companion.lean) allows internal coincidences in a spectator when its own mixed measurements and estimates are available.
* [The generation theorem](TargetThinRank/Root.lean) uses [the new inputs](TargetThinRank/Inputs.lean) on the same array. It proves the fitted polynomial test, approximation by the first subspace and the dimension bound $26+\dim(\mathrm{lowSpan}\,G)$. It calls [the existing sparse-level proof](../target_thin_null_20270102/TargetThinNull/Root.lean).

[Proof, sources and remaining inputs](PROOF.md) · [Verification](RECEIPT.md) · [Joint import](CheckThinRank.lean)

The result is conditional. Identifying the experimental family with all physical observations, proving the required estimates for the interacting rows and identifying the classical kernel still require physical input. The null reference used to define the field space is a separate obligation. No complete `OneInputs` witness or change in the scientific assessment is claimed.
