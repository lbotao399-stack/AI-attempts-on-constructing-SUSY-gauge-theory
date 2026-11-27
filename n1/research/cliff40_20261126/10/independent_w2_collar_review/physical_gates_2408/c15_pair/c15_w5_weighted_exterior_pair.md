# C15 original weighted exterior sign pair does not cancel

Actual fixed-output N6→2 m=0 AP first lift and two full center-Haar
integrals, with original labels/priors and z=log 2, as in
c15_w5_both_s3_contact.md SHA
fa52f4161ab0d35411e23db59023a01e0b67f74acefec94ed9e800feb8fcd9c9.
Actual nonflat q_e at e=10^-22, matching gauge exterior, and uniform
predictor radius δ as in c15_w5_both_s3_nonflat_pair.md SHA
08f89357539b64f66281124036d1a1ab88c0c66fc7a7805ea07b93744f880ad9.
This integrates the **sign** of one true exterior center in addition
to the two continuous center variables; no terminal marginalization.

Let c=a+e1 be the external center whose sign is flipped. Averaging over
its fine central gauges ±I uses equal HAAR orbit coefficients, not
equal probabilities: fixed terminal noise of both configurations is
retained. At the flat reference, c has eight incident actual positive
coarse labels. Two link it to a and are already included in the
different two-S³ moments. The other six do not touch a or b and
have V=I. Their relative noise factor is exp(-12z)=1/4096,
as each alignment +1 changes to -1. This counts both orientations
on periodic side two. Original Pf, Wilson, complete tag prior, and
shared overall normalizers are preserved.

Let R_+=(D_+,Nλ_+,Nτ_+,Nλτ_+) and R_- denote the original raw
two-center jets, with signed physical angular derivatives scaled
by z for each angle. Exact for the paired restriction, up to a
common exterior factor/2, is R=R_++R_-/4096. The physical score directions in the two exteriors are
(-h0,-k0) vs (+h0,-k0). For convenience the verifier uses
(+h0,+k0) vs (-h0,+k0), simultaneously reversing both global angle
coordinates, which leaves their mixed derivative unchanged.

The exact Fraction planar Haar/Bessel quadrature, with outward
truncation per raw jet <2.461e-10, proves at the flat counterpart:
  p_flip = D_-/(4096 D_++D_-) ∈ (0.00010076,0.00010078);
  weighted within-exterior contact/z² ∈ (0.0086110,0.0086111);
  actual combined normalized log-mixed contact/z²
     = (D Nλτ−Nλ Nτ)/D² ∈ (0.0086122444,0.0086122446).
Both are strictly positive. The combined result includes the
between-exterior term p_flip(1-p_flip) ΔS ΔT, also strictly
positive here (>1.1e-6 in scaled units at flat). Averaging the
two normalized contacts unweighted would give the wrong sign.
This between term is mandatory when ultimately forming joint
raw numerator/denominator; it is in addition to the accepted
two-S³ within-exterior contact.

These strict signs survive the actual explicit nonflat e.
For the joint 2-Haar × 1-sign state, all 64 coarse-label
noise exponents differ from their paired flat counterparts
by at most 64zδ, as pinned previous predictor bound is uniform
under all three gauges and across all tags. The joint log-ratio
oscillation ≤128zδ implies total variation ≤32 zδ.
The two normalized original point scores differ by at most δ
with magnitude ≤1. As before no direct cross-angle contact
exists in each raw noise kernel. Hence the combined normalized
contact changes by at most (4+192z)δ<196δ<10^-9. The weighted
within contact also remains positive: each constituent costs
<46δ and p_flip changes by ≤32zδ, giving <110δ using the
uniform absolute scaled contact ≤1. The between component stays
strictly positive by subtracting these two bounded changes.
The same complete χχ mark is strictly moved relative to flat,
but it is constant on this true gauge-orbit subset, so its
own normalized mixed response within that subset is zero.
Only log-weight contact, a component of the outer connected
observable response, is proved positive. No ambient sign.

**Next true full orbit** has continuous SU(2) at exterior
center c too, not a two-point sign sum. The marked a→c angular
edge is now internal, so λ differentiates the actual bilinear
matrix M_ac (not an external vector); τ still differentiates
external field at b. Center b and c are not adjacent on this
native graph. Conditional on the center-a quaternion h,
both leaves integrate exactly:
  ∫_S³ exp(P_a·h) Z(||P_b+M_ab^T h||)
                      Z(||P_c+M_ac^T h||) dh .
Use all two shared labels in each branch; capture new cyclic
couplings if later integrating neighbors adjacent to both
leaves. This identity does not establish the three-continuous
center sign. No sampling/GPU/Git.

