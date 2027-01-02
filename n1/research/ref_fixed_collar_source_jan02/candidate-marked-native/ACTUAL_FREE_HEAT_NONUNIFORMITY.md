# The actual prescribed native finite heat is nonuniform in the free separated physical read

This is a rigorous free, fixed-background conditional diagnostic.
It is not a theorem about the interacting integrated law, selected
external composite Z or a nonvanishing physical Ward anomaly.
No physical mass gap is assumed. It uses the actual all-AP Wilson
sign and the existing literal raw finite-heat word dictionary.

## Actual free symbol and literal normalization

Use the cut with a minus crossing at coordinate N-1 (or its exact
signed reindex from the already verified LiteralSeam). For all
links equal to one, Paper.Free.hop_trivial is the signed forward
translation. Its AP characters have p_i=2 pi q_i/N with
q_i half-integer, centered in (-N/2,N/2]; the sign across the
boundary supplies exactly the usual AP extension. There is
no q=0 in any direction. Paper.Step02 gives negative-mass
Wilson with mass -1, four hermitian gammas and
Gamma=gammaFive=diag(1,1,-1,-1). On that actual character,

    u_i=1-cos p_i, s_i=sin p_i, b=-1+sum_i u_i,
    H(p)=Gamma*(b+i gamma.s),
    H(p)^2=lambda(p)^2 I,
    lambda^2=b^2+sum_i s_i^2=1+2 sum_{i<j} u_i u_j >=1.

The sign operator is defined by the existing Paper.Step02
overlap, so the symbol is D_inf=(I+Gamma H/lambda)/2.
This is the actual negative-mass Wilson normalization, not
the alternative D without factor 1/2.

For the finite heat use the independently verified original
reference word dictionary at research/ref-proof-jan02 commit
0b697956022602906c110d5ed6d931efa23a50a6,
docs/maintenance/reviews/ref-actual-heat-word-dictionary-20270102/README.md,
section 1. It proves the all-word identity from actual native
Fock time s to literal raw auxiliary time u=2s:
R=exp(2sH), D_s=(P_-+P_+R)(1+R)^-1
=(I+Gamma tanh(sH))/2. The original native donor Lendc
uses ratioRF with Fock time T=radiusB(hat x n) (not raw u).
Thus s=T here, not T/2. The whole scalar normalization and
paired phase cancel in the SAME fixed-gauge normalized read;
no new scalar density or separate auxiliary integration.
The actual literal C=Paper.chargeConj is real skew unitary,
commutes with Gamma; the raw two-letter ordered contraction
is -(C D_T)^-1=-D_T^-1 C^-1.

Writing f_T=tanh(T lambda)/lambda and a_T=1+b f_T,

    D_T=(a_T I+i f_T gamma.s)/2,
    D_T^-1=2(a_T I-i f_T gamma.s)/(a_T^2+f_T^2 |s|^2).

Both formulas are direct consequences of the Clifford relation.
D_T is invertible for finite T: ||tanh(T H)||<1. The sign limit
has no zero on the actual AP grid: b>=0 gives a_inf>=1, and
if b<0 then any zero would require all sin p_i=0; within b<0
this forces p=0 (excluded). Equivalently this follows from
Paper.Free's exact no-constant statement.

The opposite-chirality raw ordered contraction (one plus
and one minus, hence charge zero modulo 4) is the corresponding
block of

    +2 i f_T gamma.s C^-1/(a_T^2+f_T^2 |s|^2).

The diagonal a_T term is not in that block. This fixes the
relative sign from the actual raw dictionary, not a generic
Dirac-propagator convention. The same expression with
f_inf=1/lambda and a_inf=1+b/lambda is the literal massless
sign read. No additional centered bilinear -6 contact is
present at disjoint physical source supports.

## True top size and actual rate

For fixed observing x>0, m, B and odd L>1, the original
native top is mesh=m L^n, cell=2 B m L^n, as established
in ACTUAL_TOP_HEAT_MARK_ERROR. Let N=cell.val and keep
physical side ell>0 fixed, lattice spacing a=ell/N.
The native Lendc heat T=ceil(log(x+n billX(L))^2), with
billX(L)=group.slopeConstant log L and fixed positive
slopeConstant. Thus T=O(log^2 n)=o(log N), and
T -> infinity. The exact test concerns this fixed-observing
long tower, not the separate level-zero cutoff size.

Fix any continuum AP momentum q in (Z+1/2)^4 and p=2 pi q/N.
Then b=-1+|p|^2/2+O(|p|^4), lambda=1+O(|p|^4), s=p+O(|p|^3).
Using the exact identity a_inf=|s|^2/(lambda(lambda-b))
for b<0, and

    a_T=a_inf+(-b/lambda)*(1-tanh(T lambda)),
    1-tanh(T lambda)=2/(exp(2T lambda)+1),

we find a_T/(2 exp(-2T))->1:
T(lambda-1)->0 and |p|^2 exp(2T)->0.
In particular a_T dominates |s| along this actual sequence.
Thus the physically scaled finite heat opposite block
a * [ -D_T^-1 C^-1 ]_{+,-} tends to zero; for example
its norm is O(a |p| exp(4T))=O(N^-2 exp(4T))->0.
In contrast, the sign block tends to the nonzero continuum
symbol

    [ +2i gamma.k C^-1/|k|^2 ]_{+,-},
    k=2 pi q/ell.

It follows by the same calculation that the full norm
a||D_T^-1|| tends to zero at the fixed q, whereas
a||D_inf^-1|| has a finite nonzero limit. The controlling
residual mass in this diagnostic is of order exp(-2T)/a
and diverges along the prescribed long-tower limit.
This is a regulator nonuniformity, not a physical gluino mass.

## Separated position-space probes and full-mode domination

The above mode diagnostic extends to actual disjoint
smooth source probes, not only plane waves.
For all centered p in the full AP grid and T>=1, lambda is
uniformly bounded above (e.g. sqrt(53)) and below by one,
so f_T>=tanh(1)/sqrt(53)>0. If b>=0 then a_T>=1 and
||D_T^-1||<=2. If b<0 all u_i>=0 and sum u_i<1, hence
each |p_i|<pi/2 and |sin p_i|>=(2/pi)|p_i|.
The Clifford relation gives exactly

    ||D_T^-1||=2/sqrt(a_T^2+f_T^2 |s|^2)
               <= C/|p|.

A uniform C/|p| also bounds the b>=0 region since
|p|<=2 pi on the full centered four-dimensional cube.
The same bound holds for infinity. Thus a||D_T^-1||<=
C' / |q| for ALL centered AP modes, not only small p,
and the same after fixed C and chiral projection.
One may use the numerical upper constant sqrt53 for lambda:
b lies in [-1,7], |s|^2<=4.

Take smooth AP test spinors f,g on the physical torus,
supported in disjoint positive-distance coordinate patches
away from the chosen seam, with complementary chiralities.
The charge assignment is the literal raw quarter of
Paper.Step11, so the ordered product has charge zero.
For the raw fields normalized as engineering dimension 3/2,
use a^4 sum_x a^(-3/2) f(ax)^T lambda(x), and similarly g.
The exact conditional two-point sum is

    ell^4 sum_{centered q} f_N(-q)^T
       (a * [-D_T(p)^-1 C^-1]) g_N(q),

with the chosen opposite chiral block, where
f_N(q)=N^-4 sum_x exp(-i2 pi q.x/N) f(ax).
The coefficient ell^4 a comes from a^8 * a^-3 times the
two N^4 sums and the inverse Fourier factor N^-4;
no hidden field strength/volume normalization.
If alternative sign conventions for the Fourier characters
are used, both tests and the symbol transform together.

The AP Fourier series of a smooth test is absolutely
summable with arbitrary polynomial decay. Sampling exactly
aliases f_N(q)=sum_{k in Z^4} fhat(q+N k), with the same
half-integer class. Uniformly for centered q, this gives
|f_N(q)|<=C_M (1+|q|)^-M for any fixed M (take a stronger
decay exponent for the alias sum), and f_N(q)->fhat(q)
at every fixed q. Use the full-mode bound just proved to
dominate by a summable sequence on the fixed half-integer
grid, regarding absent modes as zero. Dominated convergence
shows the normalized FREE finite heat conditional read
tends to zero for every such separated opposite-chiral
smooth pair. The corresponding sign read tends exactly to
the continuum massless Green pairing with symbol above.

There exist disjoint-support smooth probes for which that
sign pairing is nonzero. Otherwise the associated opposite
chiral Green distribution would be supported only on the
diagonal: disjoint coordinate neighborhoods detect every
off-diagonal distribution (products of test functions
span densely on those rectangles). In translation-invariant
AP coordinates this means support only at the origin.
A finite-order distribution supported at one point is a
finite sum of derivatives of a delta, and its AP Fourier
coefficients are polynomials in q. But the actual nonzero
continuum opposite chiral symbol decays like 1/|q|, which
no nonzero polynomial on the half-integer grid does.
Hence there is an off-diagonal nonzero distribution, and
suitable disjoint smooth test components detect it.
The above normalized finite heat read loses this correlation
even though the exact omitted log has superpolynomially
small per-root coefficients in the UV clock.

The independent checker verify_actual_flat_heat_nonuniformity.py
evaluates the explicit Paper gamma matrices, matrix exponential
formula for R, inverse and opposite block on 30 finite
parameter cases (all PASS). Its example depth ratios use an
illustrative fixed positive clock, not an exact selected
slopeConstant fit; the analytic proof above covers the actual
fixed positive billX(L). The sign comparison is rigorous
independently of that diagnostic.

## What this does and does not obstruct

This proves there is no general uniform comparison on the
actual weak-field support between the prescribed finite
heat and the massless sign normalized physical reads at
engineering normalization, even for a charge-zero separated
pair. Flat U=1 lies in the admitted support; it is not a
claim about its measure in the interacting gauge integral.
It does not show that the interacting full or scalar selected
continuum fails, or that a specifically compensated physical
Z cannot alter a comparison. It identifies a concrete failure
of a uniform argument that only uses the local H^-2 heat
price.

To restore the FREE comparison on these fixed modes one
needs exp(-2T)/a ->0, i.e. 2T-log N ->+infinity, using
the same physical a. This could be obtained by increasing
heat time with depth, but the original actual top donor
uses T=radiusB(hat), and its interacting scalar/excitation
price, pressure compensation and support ledger were derived
on that schedule. Changing T would require revalidating
those actual native source suppliers and the SAME limiting
physical scalar sign law, not a free adjustment of an
external parameter. A direct positivity route for the
physical selected scalar law or a genuinely normalized
interacting marked transfer may avoid this uniform free
comparison. No such route is claimed here.
