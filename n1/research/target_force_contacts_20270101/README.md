# Two separated equations on the doubled lattice

For the actual Wilson family of `Paper`, take one strength letter at \(y\) and a variation at \(x\). The centered **gauge equation** has an exact signed remainder after Haar integration. The centered **fermion equation** admits a pointwise estimate by the original empty density. Both conclusions hold at finite cutoff, including configurations on which the Dirac operator has a kernel.

## What is proved

Write \(d\) for the periodic lattice distance, \(A=557056\), \(r=1023/1024\), \(h=511/512\). Use the original opposite seam, doubled gauge variables, link blocking and vacuum. For the quantitative statements take \(1+2m<d(y,x)\).

* [Exact.lean](TargetForceContacts/Exact.lean), `force_identity`. If \(y\ne x\) and \(y\ne x-\hat\mu\), the weighted sum of two centered forces equals the expectation of the two signed rows of [the overlap derivative](../target_overlap_row_20270101). The incoming coefficient is \((\operatorname{Ad}V_{x-\hat\mu,\mu}^{-1})_{ab}\) inside that integral. This equality only needs `IsCutoff`. It makes no assertion about the absolute integral of the whole centered force.
* [Exact.lean](TargetForceContacts/Exact.lean), `force_bound`. Under the additional support condition `OnSupport` and \(\beta>0\) the absolute value of the physical reading is at most
  \[
       \frac{(1+\sqrt3) A r^m\sqrt3}{\beta}
        \sqrt{1+2|Q|}.
  \]
  Here \(Q\) is the actual second coefficient in the centered mass polynomial at this same cutoff, with no change of bare parameters. [Array.lean](TargetForceContacts/Array.lean) gives the version in terms of four ordered fitted bilinear readings and a recovering row on one `OneArray`. This version still contains the number of sites and inverse spacing factors.
* [Equation.lean](TargetForceContacts/Equation.lean), [Vacuum.lean](TargetForceContacts/Vacuum.lean) and [Fermion.lean](TargetForceContacts/Fermion.lean). For one strength spectator the normalized fermion remainder has integrated absolute value at most \(256h^m\sqrt3\). Only `IsCutoff` is required. The proof contracts the *full* equation, including its nonlocal row. No susceptibility is used here.
* [Local.lean](TargetForceContacts/Local.lean), [Smear.lean](TargetForceContacts/Smear.lean) and [Separated.lean](TargetForceContacts/Separated.lean) allow a local strength coefficient and finite deterministic linear combinations. If the sum of absolute weights grows at most polynomially in a common separation parameter tending to infinity, the smeared fermion remainder decays faster than every inverse power of that parameter.

## How to read the proof

[PROOF.md](PROOF.md) specifies the ordered four-slot formula, the convention for the force, the two separate uses of separation and the exact limits of the comparison with the earlier manuscript. [CheckForceContacts.lean](CheckForceContacts.lean) imports the full package and audits the public names. See the [receipt](RECEIPT.md) for the source pins, replay and commands.

These results concern one oriented strength letter and the indicated equations. A complete variation with fitted coefficients, higher spectators, general coincident contacts, a uniform bound on \(Q\), and the registration of the selected physical histories remain separate. In particular, this package does not provide `BreakingVanishes`, a new inhabitant of `OneInputs`, or a change to a public score.
