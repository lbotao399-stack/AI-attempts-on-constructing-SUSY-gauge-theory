# C15 exact common-centralizer selection rule, what truly breaks it

Original October pinned native fixed output first N6→2 AP, original four
centers a,b,c,d and oriented retained labels as
c15_w5_four_s3_cycle_transfer.md
118620b562e5f9b3defaf6e7d1fd53e089f00aa6fd3d3d107aa2f5e2162d031a.
Keep true degree-L radial/score truncation and its signed TV error as
c15_w5_radial_projection_jordan.md
75cb10e35d710adc37caa6f84457ba6f706d9415243547402b3aa8cbe9ca6313.
This note explicitly separates aligned exact scope from generic bodies.
All orientation and original score/derivative labels are retained.

**Actual nonflat common-centralizer stratum.** Write T=iσ1,
E=span_R{I,T}, and let Rθ be simultaneous quaternion conjugation
by exp(T θ/2): it fixes E pointwise and rotates E^⊥ by θ.
In the actual native one-link rational nonflat defect q_e∈span{I,T}
at e=10^-22 (all other links I, or the prior central exterior
flips), every compact link and every fixed V commutes with this
subgroup. The marked angle generators are also T. Since the
original minimizer/fallback frame and predictor have exact
joint equivariance with all original tag identities and same
cutoffs, their unrotated values must lie in the centralizer
E∩SU(2), tag by tag, including in this genuinely nonflat test.
This follows by applying the symmetry to the *same* fixed
input, not by approximating its predictors with flat ones.
True external fields then lie in E. Each shared oriented
edge's real quaternion matrix, and its actual derivative,
commutes with Rθ: left/right multiplication by elements
of E and inversion-derived orientation formulas are
equivariant under this conjugation. No orientation averaging.

On this exact native stratum, each true W_j(h,k) satisfies
W_j(Rθ h,Rθ k)=Rθ W_j(h,k), and the real scalar radial
and derivative leaf products are invariant under the
SAME simultaneous rotation. Set u=h0+ih1, v=h2+ih3;
u is neutral and v has integer weight +1. The analogous
separators for k have the same charge convention. Each
leaf squared radial argument is a sum of charge-zero
single-root terms and a mixed root bilinear with h/k
charges (+1,-1) or (-1,+1); hence its degree-L radial
polynomial only transfers charges |m|≤L. A first raw
score factor W·ell is also such a scalar quadratic with
mixed charges at most 1, accompanied by degree L−1
radial derivative, so it obeys the same bound. The
two-leaf product conserves m_h+m_k=0 and |m_h|≤2L.

**Exact mode counts and the actual contraction.** Through
degree D the real harmonic dimension of S³ is
Σ_(n=0)^D (n+1)^2. After complexifying, the multiplicity of
charge m in degree n harmonics is n−|m|+1 for n≥|m|.
One proof counts monomials in u,ubar,v,vbar with difference
of v exponents fixed, and subtracts the degree n−2 count:
multiplication by |h|² has charge zero, and harmonic
decomposition respects this symmetry. Thus total
n_m=(D−|m|+1)(D−|m|+2)/2. Summing over m counts the real
dimension as well, since conjugate charges are paired.

For L=12 and D=4L=48, a completely dense joint basis was
40,425² = 1,634,180,625 pairs. Exact common-charge
selection reduces it to Σ_{|m|≤24}n_m² = 28,754,585
potential pairs, about 56.8× fewer (not a CPU runtime).
The unmarked root tilts exp(P_a·h),exp(P_d·k) are each
independently charge zero. Thus only the final m_h=m_k=0
component contributes to the integrated four jets; its
output basis has ≤n0²=1,500,625 pairs. DO NOT delete
each leaf's charged components before multiplying:
their opposite charges contribute to this neutral product.
For one concrete exact approach, resolve the discrete
relative azimuth on ≥4L+1 equally spaced angles at fixed
two disks; its zero-frequency projection for the truncated
products is then exact and retains all leaf charge
convolutions. Single-root neutral polynomials depend only
on two planar coordinates, since |v|²=1−|u|².
An equivalent per-root tilted polynomial moment contraction
recovers the same admissible component; root tilts do not need
exp truncation for that analytic route. The counts are upper
bounds, not evidence of dense materialization or generic
zero-angle speed.

**Genuine original exterior breaking the common centralizer.**
At the actual flat pure-gauge reference retain the previous
fixed angle output V, all face gauges still integrated
and all local neighbor multiplicities unchanged. Change
the external embedded site a+e2 by iσ2 and d+e3 by T(iσ2);
both are outside the face, each adjacent to just its
own one face center. Its two true periodic positive
labels contribute 2g to that external field instead of 2I
(both V=I, incoming/outgoing alignments give same real
trace). Thus P_a/z=2I+2iσ2 and P_d/z=2I+2T(iσ2), while
P_b/z=P_c/z=4I. All internal original matrices from the
face survive, in particular I−J for an internal leaf
(J is real left multiplication by T). A common O(4)
rotation commuting with that matrix must commute with J.
Fixing e0 from b/c fields then fixes e1=J e0. Fixing
a's nonplanar field fixes the e2 direction and therefore
e3=±J e2 (with fixed convention), making the common
rotation identity. In particular the earlier common SO(2)
has been genuinely broken by legal original gauge exterior
variables, despite the fine field being pure gauge and all
adjoint scalar action/Pf/source values unchanged. Both root
tilts now may have transverse charges. Arbitrary simultaneous
SO(4) is not native because oriented edge matrices and
external vectors are fixed; independent per-root changes of
basis merely transform the couplings, they do not prove a
common selection rule. This example only rules out the
common-conjugation reduction, not every conceivable sparse
algorithm for arbitrary actual nonflat exteriors.

**Separate signed remainder.** All charge elimination here is
exact on its actual aligned domain. Degree-L pre-contraction
pointwise radial error for each plain raw jet is unchanged,
<4.3e-8 of true original Jordan TV at L=12 (and times proven
mark envelope for h-weighted). Propagate this absolute signed
raw remainder into the same signed denominator, separately
from any future approximate harmonic truncation, geometry
coverage and Jordan imbalance. No rotation argument makes
a signed body positive or controls the true remaining signed
mass. Verifier checks harmonic multiplicities, actual labeled
exterior incidence, and exact quaternion common-equivariance/
countercontrol. No sampling/GPU/Git/Calendar.

