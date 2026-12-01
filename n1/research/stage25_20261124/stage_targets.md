# Targets for the next five construction points

Recorded on 24 November 2026, before the new analytic proofs and their independent review were completed. The starting repository is main at `f554a6aee0f0eb2e94b859e9d5c4d917a316ff73`, with the separate research contribution in pull request 6 at `11cdc3207decc85fb4fb053057bf122dde6e9be2`. The weights and starting credits below are unchanged from that contribution.

These are declared research-milestone weights. They are not a probability of constructing the theory, a fraction of elapsed work, or a numerical estimate of the remaining time. A completed theorem can earn the specified credit; a plausible argument, a finite matrix test, or an unverified uniform hypothesis cannot.

| Construction gate | Weight | Starting credit | Conditional target |
|---|---:|---:|---:|
| Finite-cutoff joint functional and fermionic sources | 10 | 10 | 10 |
| A regulator with locality, positive reconstruction, and controlled mass/chirality | 10 | 4 | 7 |
| Uniform joint gauge and gluino integration through ultraviolet scales | 25 | 4 | 6 |
| Nontrivial joint continuum hierarchy and infinite-volume state | 20 | 0 | 0 |
| Renormalized supercurrents, Ward identities, and contact terms | 20 | 2 | 2 |
| Supercharge domains, exact algebra, and supersymmetric vacuum | 15 | 0 | 0 |
| **Total** | **100** | **20** | **25** |

## Wilson targets: three conditional points

1. **Fermionic observables, not just normalization.** Prove the exact local Majorana source-insertion map, including odd insertions and coincident-time ordering. Bound the resulting operators independently of the spatial volume for each fixed hopping parameter strictly between zero and one sixth. Retain the physical gauge constraint. No division by a background Pfaffian is permitted.
2. **The physical quantum system.** Construct the positive injective physical transfer operator and its selfadjoint finite-volume Hamiltonian using the same Wilson regulator. Explain the temporal holonomy in a thermal trace and prove that the bounded local source operators are quasilocal with volume-independent estimates. Thermal partition-function identities by themselves do not meet this target.
3. **A fixed-spacing infinite-spacetime state with fermions.** Prove subsequential convergence on a stated gauge-invariant observable algebra, with all its fermionic source coefficients and reflection positivity retained. Identify precisely whether the algebra includes electric observables and whether a continuous-time Hamiltonian is claimed in the limit. Compactness of bounded gauge-link functions alone does not meet this target. This earns no continuum-limit credit.

The three remaining points in this ten-point gate are reserved for the missing mass/chirality control on a common viable route. In particular, the free massless value does not establish an interacting critical trajectory.

## Native fine-fermion targets: two conditional points

4. **All determinant degrees.** Complete the local estimates for the existing heat-renormalized gapped Majorana factor through the four low operator degrees, retaining the full nonlinear dependence on the original links and on the averaging map. State a quantitative, volume-independent local norm and prove the bound in that norm. Defining unspecified counterterms or assuming a volume-independent analytic estimate does not meet this target.
5. **A reusable source-inclusive integration output.** Combine the full determinant estimate with uniform localized fermionic source bounds and a local coarse quadratic kernel, leaving all coarse zero modes and their source coefficients present. Specify the output norm and verify the hypotheses actually used. Repeating the existing Schur-complement identity alone does not meet this target.

This module integrates the gapped fine fermions. It does not integrate the fluctuating gauge field or the massless coarse fermions. These two points therefore do not imply that a joint renormalization-group induction closes.

## Accounting across the two routes

The Wilson and native constructions are alternatives under investigation. The table measures the declared research program; it is not a claim that Wilson positivity and native chirality have been proved for one measure. Each theorem must retain its own regulator label. The continuum and supercharge gates stay at zero unless their stated conclusions are proved for a single construction.

An initial candidate was to reserve all five points for a source-inclusive joint blocking theorem. Before outcomes were available, independent review identified the five more specific targets above as another substantive allocation within the unchanged weights. This document fixes that allocation. If any target fails its analytic review, its point remains unearned; the allocation must not be changed afterward to force the requested total.

## Review requirements

Every claimed analytic bound must be reviewed separately from the exact finite-dimensional certificates. The certificates check signs and finite algebra. They do not certify uniform estimates or continuum limits. Any newly discovered gap must be recorded, and neither main-branch work already counted in the baseline nor an earlier pull request can receive credit twice.
