# Rooted SU(2) orbit lift onto omitted p directions

Original AP N6 beta8, full |m|≤1/41472, same true full x, repaired w
geometry, paired physical r inversion, all 835 quiet choices now at
their earlier 1e−9/2.4e−9 two-sector widths, and all remaining physical
bulk/last caps unchanged except p. The old p cap was chord 4e−13
around θp=2 arctan(.0009), oriented along e1. The newly supported
p orientation runs over the original omitted S² set ||n−e1||>1e−9.
It is disjoint from the old patch and compatible with original W'
near-I radii. This is not a statement about all W' or ambient AP.

Do not assume an arbitrary union of rotated caps preserves signed
averages. Instead first freeze n=e1 and replace the p cap by an
actual radial Haar band θ in [θp−a, θp+β], a=4e−13,
where β is uniquely defined by
  integral_{-a}^{β} u sin²(θp+u) du = 0.
The differential is the true positive geometric radial Haar measure.
Monotonic sin² near this θp proves β≤a, and the directed elementary
sinθp±a inequalities prove β≥.99a. This balances the true first
radial moment exactly, not by a symmetric-coordinate approximation.
Current C/S/Pf/W are kept in the signed integrand, including all
clover and B0 changes. For p, the genuine dynamic class Hessian
is <=801429.1776 and its second moment is ≤a²; combine the other
62 old Hessians at their original cap moments. This also accounts
for the original p/r Wilson factors and complete moving x tilt as
before. Last-axis pad <6.86282e−19, giving strict common paired
raw half-sum <−3.74051e−19 and repaired original ratio <−2.03650e−16
uniformly on the full target mass and each earlier quiet geometric cell.

Then use exact global SU(2) conjugation on the rooted link variables;
all identity tree links are fixed. Color rotations commute with
the actual r inversion, transform b,c,e,q and w covariantly under
q=w b e c^-1, preserve full x Haar, leave the true real Wilson/H
class functions unchanged, rotate D/source in the true color space
and preserve Pf orientation (SO3 rotation has determinant +1).
The small endpoint r caps, rotating w tube, identity caps and all
prior quiet selections are invariant under the stabilizer of e1.
For a p direction n choose any rotation from e1 to n and rotate
the entire conditional fibre, not p alone. Disintegrating p Haar
as sin²θ dθ times uniform S² gives the same sign for each oriented
fibre *after its true radial integration*. No overlap multiplicity
or orientational reweighting is hidden in the proof.

Original-law denominator comparison against the old enlarged patch:
both the new p radial band and old chord cap density differ from
the same fixed-angle p reference by at most exp(±2.89e−11), uniformly
in all nonp fields. This uses true rank-eight p Wilson–Dirac update
and actual six Wilson plaquettes; exact color conjugation then
identifies the denominator for every new conditional direction.
The geometric radial-vs-cap gain (before excluding the tiny e1
cone) exceeds 1.20892e20, from the exact normalized SU2 radial
Haar and chord cap Jacobian. The omitted-axis set has sphere mass
1−2.5e−19 and contains none of the old p caps (their axis offset
is <2a/(sinθp−a)). Including native positive density comparisons
still gives original denominator >10^20 times the old patch.
This is recovery of genuine residual global orbit measure in
tree-fixed coordinates, not a new count of gauge-inequivalent
configurations or a lower bound on absolute ambient share.

Replay in the restored original C14 replay tree:
  python3 -W error e07_kl_wide_x_rooted_color_orbit.py
