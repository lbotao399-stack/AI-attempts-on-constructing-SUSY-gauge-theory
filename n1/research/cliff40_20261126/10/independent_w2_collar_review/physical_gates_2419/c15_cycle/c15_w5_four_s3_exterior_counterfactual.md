# C15 real exterior sign reversal after all four continuous centers

Original N6→2 first m=0 AP bare lift, original fixed V and marks,
noise z=log2, and four SU(2) centers as
c15_w5_four_s3_cycle_log2.md SHA
f9e811a74a9539e27ab8550e5c99b63ee163d731a9360f3f6955264813e8f92f.
Actual Block.lean b5b53828c5fb3fe94e1a69a4b0a24625371290ad
and History.lean 33365810cb4e12dac569e2e3b8d5436268614c0f
at original October 3456e5e75cf8d4cd558955a5c7638fba2d68f464.
Neither fixed outputs nor complete original tag priors are changed.

Let face centers be a=0,b=a+e0,c=a+e1,d=a+e0+e1.
At the genuine exterior case flip only the four fine coarse-embedded
centers b+e2,b+e3,c+e2,c+e3 by -I. They are four distinct
sites, none on the face. Actual incidence relative to this face:
each exterior is adjacent to its unique parent b or c and
touches no other face center; on native side two both true
positive labels in the matching axis touch that parent.
All 8 internal labels of the original face, including forward
marked a→c and b→d and the unmarked reverse labels, keep the
same quaternion coefficients. All eight coarse vertices outside
the involved sites are otherwise untouched. At the paired
flat fine fields the Wilson plaquettes, original tag priors,
thermal AP first lift and complete χχ are identical. This is not
a symmetry of the fixed-terminal noise, and the four flipped
exteriors are NOT covered by the four Haar gauges being integrated.

The true normalized orbit therefore has external fields
(P_a,P_b,P_c,P_d)/z=(4,-4,-4,4)e0, vs (4,4,4,4)e0 previously.
Only the signs of the b,c fields change. Both actual mark
derivatives are still internal, ∂τ W_b=−z k and
∂λ W_c=−z h. With original q=h·k,j=h·Jk:
 B/z²=22−16x−8(u−v)+4(q+j),
 C/z²=22−8(x+y)−16u+4(q+j),
 b_raw/z=−z(−4u+1+2q) Z'(sqrt B)/sqrt B,
 c_raw/z=−z(−4x+1+2q) Z'(sqrt C)/sqrt C.
All equations follow from inserting \(P_b=P_c=-4z e0\)
in the exact two-separator loop formula. The root exp is
unchanged. The actual raw weighted mark integrands can now
have either sign at individual nodes, so the checker uses
absolute Horner/product/sum errors (as valid for the original
signed score factors), not a positivity assumption on raw.

The SAME degree-29 exp/degree-15 radial exact polynomial cubature
and fully outward node/weight, tail, binary64 operation budgets
from the positive reference apply without loosening: field
norms are unchanged, all input changes linear signs, so
E=0.012 per raw moment still holds. In particular elementary
polynomial Horner at B,C≥0, and signed score multiplication,
are covered in the same 513³ absolute per-node sum bound.
The replay checks every candidate node and coefficient using
exact Fraction brackets. It also independently checks original
edge incidence and actual residual fields. The negative
normalized quotient is certified using
  (raw_det-error)/(D-E)^2  and  (raw_det+error)/(D+E)^2
as lower/upper endpoints with raw_det+error<0, opposite
denominator endpoint ordering from the positive sign case.
Numerical raw diagnostics are roughly
(18.9449247,−0.47917518,−0.47917518,−0.0018646959),
but proof is the outward denominator/score interval. It gives
  -0.0015 < ∂λ∂τ log F/z² < -0.00001,
versus strictly positive (0.0097,0.0101) for the native
unflipped exterior at the same z.

The explicit nonflat q_e defect ε=10^-22 plus the four central
flips has identical moved complete χχ to the unflipped nonflat
case. Original neighborhood certificate is uniform over all
labels and gauge transforms. Since uniform normalized raw score
and weight control gives orbit log-contact perturbation
<196δ<10^-9, both signs persist at that exact real nonflat
control. Pointwise no global common sign even after four
genuine continuous centers. The successive outside orbit
integration is still mandatory to infer any total normalized
response, and the invariant χχ alone cannot determine these
log-contact signs. No sampling, GPU, Git, or Calendar.

