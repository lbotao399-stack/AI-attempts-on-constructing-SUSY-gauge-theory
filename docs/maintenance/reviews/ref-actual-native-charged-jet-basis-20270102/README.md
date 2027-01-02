# Concrete charged degree-three/four same-side jet basis and local right inverse

This supplies the missing *linear spatial-jet extraction and lift*
for the physical same-side chiral bilinears identified in
ref-actual-native-probe-charge-gap-20270102 (a83e1f19).
It is not the full analytic marked RG, and does not assert
the present native mixed-only Hove.jetsL already implements it.

## 1. Literal extractor and normalization

Use ordinary unpermuted physical spin convention C_+=J,
C_-=-J, J=[[0,1],[-1,0]], and the real adjoint color basis
of dimension three. In the original physical sigma dictionary,
the -6 contact is already removed; the local chiral source
is the plain quadratic B_s= sum_ij (C_s⊗I_3)_ij r_i r_j,
with r_i=put in the upper half, r_i=-takeF in the lower,
after the exact original site-local invertible basis change.
At a same-site color invariant flat source, use the
coefficient convention (1/2) sum_ij K_ij r_i r_j with K
skew. Thus the physical B_s has K=2 C_s⊗I_3, not C_s.
The extractor for its coefficient is

     b_s(K) = (1/12) sum_ij (C_s⊗I_3)_ij K_ij.          (1)

The factor twelve is twice the six squared unit entries of
C_s⊗I_3. This gives b_s(2 C_s⊗I_3)=1 exactly. The two
same-side sectors do not mix in this extractor; any physical
basis reindex, AP sign and fixed local J inverse from the
original sigma dictionary is carried before reading (1).
No added Wick contact.

More explicitly, the same-side doubled ribbon coefficient
is the original Prism.portB with BOTH Bool labels equal:
portB(F.val,(true,i),(true,j)) or the false,false counterpart.
In the ordered two-creation basis this is exactly the
antisymmetric coefficient K_ij of (1/2) sum K_ij put_i put_j.
This follows directly by applying to the vacuum:
put_i put_j|empty> is a unit signed two-element basis vector
for distinct i,j, reverses sign upon swapping, and vanishes
when i=j. Unlike Haro.orbitPH, this reads the missing sector.

## 2. Genuine color invariant dimension

Let S be either two-dimensional Weyl spin half and C be
the complexified real adjoint color representation. Then

  Λ²(S⊗C)=(Λ²S⊗Sym²C) ⊕ (Sym²S⊗Λ²C).

The invariant color bilinear in C⊗C is one-dimensional,
spanned by delta (irreducibility of the adjoint; invariant
metric is symmetric). Hence the local same-side invariant
skew tensor is exactly a scalar multiple of J⊗I_3.
In particular each physical chiral half adds ONE complex
dimension of degree-three zero-spatial-derivative relevant
source. No representation of the opposite half is used to
span it. The existing mixed basis cannot stand in for it.

## 3. Exact first-spatial-moment extraction and finite right inverse

For a physical root o and a complete retained injective
integer lift of the actual two endpoint positions, use the
same physical root frame transports for both endpoint/color
slots. Work with the transported skew source
K(x,y)=-K(y,x)^T, where x,y are lifted offsets from o
(with their actual full path and mask provenance). The
true flat spatial moments are

 K0 = sum_xy K(x,y),
 M_mu = sum_xy x_mu K(x,y),
 N_mu = sum_xy y_mu K(x,y).

They obey K0^T=-K0 and N_mu=-M_mu^T, simply by relabeling
(x,y)↔(y,x) with the same integer lift. This is not a
statement of invariance under arbitrary torus shortest lifts,
and includes actual winding terms when their labeled lift
is retained. On the complete local root chart, the
degree-zero color invariant K0 belongs to the one-dimensional
space of Section 2, while each M_mu can be an arbitrary
2×2 spin matrix tensored with delta. There is no further
skew constraint on M_mu alone: the other endpoint moment
is its negative transpose. Hypercubic/discrete charge
symmetries may further restrict the admitted source, but
they cannot make the mandatory physical b_s vanish.

A direct right inverse exists on the actual root site and
one positive neighbor in each coordinate, all distinct on
the admitted native side (>20). Given a skew K0 and four
arbitrary color-invariant M_mu, set exactly

 K(e_mu,0)=M_mu,
 K(0,e_mu)=-M_mu^T,
 K(0,0)=K0 - sum_mu (M_mu-M_mu^T),

with ALL other coefficients zero. The diagonal block is
skew. The sum of blocks is K0; only K(e_mu,0) contributes
to the first endpoint moment M_mu, and K(0,e_mu) gives
exactly N_mu=-M_mu^T. This is a full explicit linear
right inverse, preserving degree and sign, on a fixed
read roster of the root and its four actual positive
one-link neighbors. Do not silently use a fine one-link
neighbor as a coarse one without the true stride.

For the curved gauge-covariant extension of this local
lift, let T_mu be the original adjoint physical
transporter from that neighbor to the root (the actual
two raw links for an ordinary midpoint-to-midpoint
positive step; any extra actual coarse path remains a
read). Replace the neighbor slot by its parallel-transported
reader in the root frame, and use the exact reversed
transpose in the partner block. Under independent local
gauge transformations this gives the two endpoint
covariance and the two root color factors cancel in each
invariant tensor. The transported flat coefficient is
unchanged, and the explicit physically rooted gauge
reads are only those genuine link paths. On a marked AP
support the original sign of each physical path is kept;
a local root direct lift in a fixed sign chart can use
the corresponding signed transporter. No global removal
of AP phase follows from this local construction.

Because the two halves are disjoint, all these quadratic
source terms are commuting elements of the isotropic
reader algebra even when supports overlap, as proved
in the previous packet. Thus the exact exponential
mixed derivative rule for distinct source labels of
Liss/Lamp.votM still applies algebraically, with the
original physical scalar contact kept separate.

## 4. Native integration scope

The charged spatial-moment spaces above give the actual
missing extra local degree-three coordinates and the
degree-four first-moment dependencies, including a
finite nonopaque linear lift. They are the same
engineering grades as Brood/Rim.chipH (L^-3 and L^-4);
that is power counting, not a proof of the real fitted
charged anomalous dimension or wave bound.

To use as a real source, extend ArcΦ, extract the
same-side portB blocks, and add the same-side jet
components to the original low-jet subtraction/matching
equations on actual complete rooted charts. Re-prove
the small-source norm, the actual measured charge
block inverse estimate and full force/flag/covariance
emissions; no arbitrary new refit. Buffered.pushMark
already handles arbitrary supported Fine operators in
the coarse-to-fine direction, so this charge extension
does not need another CAR algebra. It needs the actual
forward numerical renormalization on the original
same selected law. This is an exact finite spatial-jet
source construction, no strict Lean claim or gate credit.
