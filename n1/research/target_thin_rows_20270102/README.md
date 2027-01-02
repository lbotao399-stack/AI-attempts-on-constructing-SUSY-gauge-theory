# Transport of a field equation through the lattice columns

The same downward pass that fixes the effective vector also controls the error after transporting the coefficients back up the ladder. This proves the estimates needed to apply [the rank comparison](../target_thin_rank_20270102/README.md) from one-step data and two families of integral bounds. The latter are tested on individual rows, before choosing a vector in the moving plane.

* [The effective vector](TargetThinRows/Anchor.lean) is uniquely fixed by the reference reading. [The two column rates](TargetThinRows/Original.lean) give the last-step error $L^{-9/10}$. [The estimate for combinations](TargetThinRows/Combination.lean) retains $y^{-1/20}$ after amplification, with $y$ the inverse mesh.
* [The scalar extraction](TargetThinRows/Insertion.lean) identifies the word on the original array. [The integral proof](TargetThinRows/Pass.lean) keeps the same vacuum, the external word on the right and the empty-word test. [A sufficient density estimate](TargetThinRows/Density.lean) is included.
* [The probe argument](TargetThinRows/Combined.lean) gives a uniform lower bound for the effective basis. [The application](TargetThinRows/Root.lean) yields the fitted polynomial test, approximation and dimension at most $26+\dim(\mathrm{lowSpan}\,G)$ under the remaining hypotheses.

See [the proof and exact outstanding inputs](PROOF.md), [the joint Lean import](CheckThinRows.lean) and [the verification record](RECEIPT.md). The physical single-step and integral estimates for the interacting theory remain to be supplied. This result does not construct a full `OneInputs` witness. No change in scientific status is proposed.
