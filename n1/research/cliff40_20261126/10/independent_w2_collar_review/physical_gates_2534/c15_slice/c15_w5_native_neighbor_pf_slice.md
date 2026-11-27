# C15 genuine nonflat oriented intercell exterior: low-rank Pf and actual fallback band

Original first N6→2 AP, fixed V and full native labels, β_W=8,
native z=log2 and independently declared diagnostic bare m=−1/2592.
Same true intercell temporal fine link e=((1,0,0,0),axis0) and its
unlifted exact Q5/Green polynomial from
c15_w5_native_actual_qt_pf_slice.md
a704129491ce21c8d482356070e514ef3cfbfa974ee2ac4967e5dfe604fc4f60.
True fallback geometry/margins from c15_w5_native_physical_qT_fallback.md
61d8bb548cfe465f5d812f8e5537a2b933bff44f274722c9b407e99a6632d77b.
Original canonical note15 Q1/Q4/Q5/Q6' pin
17afe8b9a789252b287ff4faab11af546ad16052. No other chart or E07
normalizer used.

Change the true spatial link f=((1,0,0,0),axis1), sharing the initial
fine endpoint of e, to exp(ε S), ε=10^-6, S=iσ2. All other fine links
except e are I. For e=T=iσ1 these are genuinely nonparallel native
link orientations, and the actual fine exterior is nonflat.
Keep the original real fixed V (the two marked coarse spatial V=T),
not a rotated output or an unknown native branch surrogate.
The task here is this fixed conditional exterior's signed integral
with exact full orientation support; no ambient estimate.

**True low-rank rather than volume determinant error.**
Let G=D_W(I,I;m)^-1. The actual one-link temporal change to q at e
has disjoint endpoint/projector rank sectors (two charged colors,
each spin rank2 per direction). The small true projected Green
matrix at endpoints is diagonal, with original ℓ=−.01648029748…
from the exact preceding Fourier replay. Woodbury gives for EVERY
q∈SU2
   ||D_W(q,I;m)^-1|| ≤ ||G|| + 2||G||²/(1−2|ℓ|) < 11.
Here ||G||≤1/(1/2−1/2592), rotation of q's color axis conjugates
D_W, and the two opposite directed blocks have unit projection/
injection norms. The second, fixed spatial change has rank≤8
(Ad difference rank≤2, spin rank2 at each endpoint) and its
norm is ≤2ε. Relative determinant therefore has at most eight
eigenvalues other than 1, each in the disk of radius 22ε
around 1. Pf orientation cannot change along the real insertion
since the relative perturbation has norm<1. Positive original
unlifted φ(q,I;m) then gives the exact same-body band
   (1−22ε)^4 ≤ φ(q,exp(ε S);m)/φ(q,I;m) ≤ (1+22ε)^4.
The constant rank eight is independent of the 15552 fine coordinates.
This is a strict signed interval for the actual unlifted polynomial
with neighboring defect, not an unweighted negative-event union.

**The old Pf scalar angular reduction genuinely breaks.** At q=T
compute exact unlifted log Pf curvature at the neighboring spatial
link in the parallel and perpendicular color axes. Use original
thermal endpoint Green from the exact Q(√3) Fourier sum for
x=(0,0), y=(1,0), w=(0,1) relative in axes 0/1:
 G_{uv}= A I+B γ0+C γ1. For each displacement, these coefficients
come from parity of the actual free modes (the two transverse
axes cancel); conjugate √3 contributions cancel exactly.
At q=T the neutral color is unchanged; the two charged colors
use actual correction
 G_q(u,v)=G(u,v)−[2/(1+2ℓ)](
          G(u,x)P0_-G(y,v)+G(u,y)P0_+G(x,v)).
Evaluate local spatial perturbation in just the x,w endpoint
spin/color block (24×24 exact sparse Fraction arithmetic). With
D_s'=δ'_s and D_s'' from original ± temporal/spatial hop projectors:
 logφ_s' = Tr(G_q D_s')/2 = 0,
 logφ_s''= Tr(G_q D_s''−G_q D_s' G_q D_s')/2.
Original γ0,γ1 may be unitarily represented by any equivalent
pair, since only these Clifford generators survive exactly.
The computed curvatures are approximately −0.162768884605392
parallel and −0.197357337152917 perpendicular; the exact
difference lies in (.0345,.0347). Evenness in s is exact:
for the perpendicular probe conjugation by T negates it,
while for the parallel probe a perpendicular conjugation
negates q to −T (same adjoint link) and negates that probe.
At complex |s|≤1/256 the conjugation-continued Ad exponential
perturbation norm ≤1/127 (rank≤8), so its Pf log deviation is
bounded by 4(11/127)/(1−11/127)<0.4 via the convergent
trace-log rank bound. Exact even Cauchy tail bounds at ε imply
   .013 ε² < logφ_parallel−logφ_perpendicular < .021 ε².
By global color covariance of the unlifted φ, equivalently
keep the actual outside link fixed and rotate just q's orientation;
the genuine Pf now depends on their relative axes, not q0 alone.

**What remains true for the full native K.** The presence of the
fixed S exterior removes the independent arbitrary conjugation used
to write the earlier exact K(t,u·T); there is no license to use the
cosh/sinhc identity for the *new* exterior. Instead compare to
the original true same-angle K(t,u) with no spatial change, for
all original labels and all actual u, not approximating by K(t,T).
On the original band |t−π/2|≤h=10^-6, every native box still
contains a temporally defected plaquette not touching f; therefore
usesMin stays false and all original axial tags remain eligible
with strict slack as before. For each true original route, mod-six
count of occurrences of either selected defect is ≤7; axial
recenter uses two routes; true connector uses two such frames
plus up to length 3. Telescoping unit quaternions (no abelian
assumption) gives ≤31 times angle change for either varied
link, hence |Δ||M||²|≤62(h+ε). This is less than the authentic
old squared discriminator margin >0.0047 on all supported tags,
uniform in original colour u by exact original conjugation.
Best/fallback is therefore preserved on the full two-link band.
At each actual t,u, varying f along its real ε trajectory
gives best output angular derivative norm ≤62; fallback ≤31.
Thus the same unmodified complete signed-noise numerator
uses actual native scalar K with
   |log(K_new(t,u)/K_old(t,u))| ≤3968 z ε.
No projected state equality is reused away from its true quarter
turn, and no assertion of continuity at arbitrary branch changes.

**Actual Wilson angular factor and integrated same-row interval.**
Exactly one actual plaquette contains both e and f. It has trace
cos t cos ε+sin t sin ε (u·S). The five e-only and five f-only
ones have their own single traces. Thus Wilson action difference
against the original row at same t,u is
 (5+cos t)(1−cos ε)−sin t sin ε(u·S),
absolute ≤ε+3ε². This too genuinely depends on relative
orientation and cannot be ignored by old cosh factorization.
Use all three pointwise rigorous ratios (Pf, genuine full K,
six/overlap Wilson), then integrate ORIGINAL t,u with the
same normalized probability Haar. The solved all-I-exterior
fallback-band integral was (0.34,0.58) h exp(-48). The proof now
gives the real same-band signed integral for this ORIGINAL
nonflat exterior in
   (0.338,0.583) h exp(-48)
in the unchanged ALL-I field Wilson/Pf/K reference units.
The reference is not redefined to the nonflat row q=I
(its native boundary does not have the old strict branch).
Exact Fraction replay pays all rational errors, low-rank positivity,
and the two true angular Pf curvatures. This is a full-orientation
fixed-exterior interval, not a response of an ambient signed
law or calculation of any actual signed angular complement.
No samples/GPU/Git.

