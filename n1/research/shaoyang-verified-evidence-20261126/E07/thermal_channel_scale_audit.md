# E07-T1: leading power cancellation is not yet physical cancellation

Source: owner PR #172, `3d9aae47d156e16f79a90f8c7928f7ef45e76d1d`, `n1/research/team_20261124/e07/README.md` §§0, 3–4. Scope: conditional normalization and symmetry checks on the proposed target, not a determination of the interacting coefficients, independent review approval, or an E07 closure.

## Keep two tests separate

Use \(a=\ell/N\), the source's **physical** dimension-\(7/2\) operators, and its proposed coefficients
\[
r_E=m/a+c_E,qquad r_B=m/a+c_B.
\]
For \(s=m/a+(c_E+c_B)/2\) and \(d=(c_E-c_B)/2\), one has \(r_E=s+d\), \(r_B=s-d\), hence
\[
max(|r_E|,|r_B|)=|s|+|d|.
\]
The proposed \(a|c_E-c_B|\to0\) and \(s=o(a^{-1})\) imply exactly \(a\max(|r_E|,|r_B|)\to0\): the coefficients of the **leading** \(1/a\) term vanish. They do not imply that the physical coefficients vanish. Even with exact mean tuning, \(c_E=1/(2\sqrt a)\), \(c_B=-1/(2\sqrt a)\) passes the proposed test and leaves both coefficients divergent. With \(c_E=1/2,c_B=-1/2\) it leaves a finite anisotropic term. Neither example claims to describe the actual model. If the intended task is only to cancel the leading linear divergence, keep T1 as written and restrict its consequence accordingly.

For physical cancellation in isolated normalized probes with a uniformly well-conditioned response, require \(s=o(1)\) and \(c_E-c_B=o(1)\), or bound the actual signed insertion after normalization. For fixed tests with response matrix \(G_N\), the relevant contribution is \(G_N(r_E,r_B)^T\). A uniform bound on \(\|G_N\|\) suffices together with \(r_E,r_B=o(1)\). Conversely, a uniform bound on \(\|G_N^{-1}\|\) means the residuals must be \(o(1)\) if both projected insertions vanish. Neither bound is automatic when the evaluation uses the full signed measure near the negative critical mass. A remainder estimate **after subtracting** the full dimension-\(7/2\) projection does not pay the unsubtracted physically nonzero projection. The route's matching between a soft-mass coordinate and the complete two-channel coefficient vector is a separate obligation.

## What the thermal symmetry actually buys

On the equal-sided \(N^4\) lattice, write \(\tau_k\) for the spin twist anti-periodic in axis \(k\) and periodic in the other axes. A proper signed coordinate permutation exchanging 0 and 2 (with the spin lift, oriented links, and all source and test labels transported) maps the compact Wilson measure with \(\tau_0\) to the model with \(\tau_2\). It sends a one-plane \(F_{01}\lambda\) projection to a magnetic-plane \(F_{21}\lambda\) projection with the appropriately rotated spin matrix. Compare components rather than identifying electric and magnetic **sums** under this rotation. The thermal spatial symmetries equate the appropriately transformed components within each class. With rotationally covariant coefficient extraction at fixed matched parameters, the apparent electric/magnetic difference in \(\tau_0\) is thus a difference of same-plane responses across two spin twists. This is not an equality within \(\tau_0\): the coordinate permutation changes the twist.

A concrete sufficient certificate at the **physical** precision is to prove that this normalized same-plane projection is insensitive to changing the twist by \(o(1)\), including any extraction conditioning and background matching. If \(X_k/Z_k\) is a signed scalar response for twist \(k\), then for \(Z_0 Z_2\ne0\) its difference is exactly
\[
\frac{X_0}{Z_0}-\frac{X_2}{Z_2}
=\frac{X_0-X_2}{Z_0}
 +\frac{X_2}{Z_2}\frac{Z_2-Z_0}{Z_0}.
\]
A bound on the numerator's difference alone is not enough. For a tree-level comparison or high-momentum window, track the scale cutoff, constants, and signed denominator; do not extrapolate to the complete source-weighted interacting sum. Equal-side geometry is required for the exact rotation argument as written. For unequal boxes the permutation also exchanges lengths. An average over twists changes the observable and is not a proof for the original thermal theory.

No new gate points. The smallest informative deliverable is an original signed, matched two-twist projection with explicit normalization and a bound carrying physical units, or an exact alternative cancellation of the leftover projection.
