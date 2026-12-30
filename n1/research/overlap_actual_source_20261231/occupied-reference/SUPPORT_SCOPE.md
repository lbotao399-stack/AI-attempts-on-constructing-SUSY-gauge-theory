# Actual coarse nonzero support (supplement to locked SOURCE_SCOPE.md)

This separately compiled supplement closes the support implication left
open in SOURCE_SCOPE.md. It does not change the locked kernel theorem or
identify the original and literal Target gauge densities or measures.

The same owner and original native4.32 base pins as SOURCE_SCOPE.md.
Additional exact archived input: current main 79291abedfb9487f0611b92140a3ba7b2ec7365b
n1/research/u04_original_full_incident_native432_20261230/XuGap/ActualU1GaugeAdmissionU01.lean
blob 3eea8d4dbb57fa6a272ff28db5cc3b3fb1d9407d; copied without changes.
The source fundamental_chord_sq establishes the SU(2) L2 operator norm
identity ||1-g||^2=2-Re tr(g). The proof is not a mismatched Frobenius
norm estimate. The space is compact normalized Haar as in the exact
original base, with its open-positive measure instance.

For any c : Paper.IsCutoff and actual fine U with
Paper.wilsonWeight β c U ≠ 0, the owner wilson_small and loop_size
give the coarse linked plaquette chord ≤ 4/1000 = 1/250 < 1/240.
The original all-four AP coordinate reindex preserves the gauge
plaquette exactly (plaquette_equal). For original g equal to each
such plaquette, its inverse chord has the same norm. The exact original
cutoffBump is Mathlib expNegInvGlue at
1 - 240^2 (2 - Re tr(g)). Positive chord margin thus makes the bump
positive at g^-1 and at identity. The literal integrand
cutoffBump(v)*cutoffBump(g^-1 v) is globally nonnegative, continuous,
nonzero at v=1 on compact SU(2); Haar's open positive measure plus the
actual support-integral theorem gives a strictly positive original
convolution collar. No sampling or lower-bound fit is used.

Multiplying the positive original plaquette factors and the positive
exponentials gives linked_original_density_pos for every actual
supported U and arbitrary real β and β₀. Thus the original historical
occupied-source theorem's nonzero gaugeDensity hypothesis is genuinely
satisfied by linkedConfig, not merely a bound on the owner D.
This supplies the input pointwise without changing the fine vacuum
denominator, which remains the only normalization for Target.

Strict replay replay-support.sh: Lean 4.32, pinned Mathlib,
-j1 --trust=0 -DwarningAsError=true, EXIT=0. 8 new theorem audits and 17
exact archived source theorem audits (25 total), all solely
propext, Classical.choice, Quot.sound. The base kernel strict replay
was 39 audits separately. Exact byte hashes in SUPPORT_SHA256SUMS;
all prior SOURCE/REPLAY hashes retained unchanged.

The original occupied word identity itself is already established in
Lean4.19 (see SOURCE_SCOPE.md); it is not yet replayed under owner
Lean4.32. The all-degree exterior coefficient orientation/read bridge
remains needed alongside that port, with one fixed sign before vacuum
division. No equality of the complete marked histories, no automatic
closure of Step16/17/18, no new physical limit claim.
