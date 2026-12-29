# Local magnetic insertion: exact reduced determinant relative-volume criterion
## Same original occupied matrix, not a new normalized ensemble

Original MagneticSource/BareLaw.lean has density_disjoint on the exact
microscopic periodic vacuum/marked pair. Their supports of different rank
cannot be pointwise compared. The same positive bare normalization and
exact BareChain transport therefore need a surgery or common lifted-history
comparison. The following identifies a way to pay the extensive determinant
factor without assuming uniform pointwise vacuum/marked domination.

At a fixed actual terminal chart let P be physicalPlus, dimension d. Let
Q_0 the actual vacuum occupied projection/range of rank d, and Q_1 the
actual marked graph occupied projection of rank d-4. Let M be the orthogonal
projection onto missing(F) (rank4, inside P, orthogonal to Q_1). These
claims are literal original NativeBand/OrderedReading conditions. Let
Q'=Q_1+M, rank d. Then on P define A_0=P Q_0 P and A_1=P Q' P.
For any actual paired orthonormal frames spanning Q_0 and Q_1, the vacuum
Slater overlap D_0 (ordered positive as in BareDet) and marked reduced volume
D_1 satisfy
  D_0^2=det A_0, D_1^2=det A_1.
Indeed for Q_1 choose L its orthonormal occupied frame, R the normalized
plus image, and N the canonical four missing frame. The complete plus
frame is [R,N]. The square cross matrix against [L,N] is blockdiag(R* L,I4):
R^*N=0, N^*L=0. Its squared determinant is det of the compressed
projection, independent of frame by the original paired determinant sign.
There is a caveat if the literal Reading.L is the preimage H rather than
the actual graph frame: d.H+d.C0 applied to L must first be Gram-normalized
or the original stationary determinant includes its Gram factor. In that
case D_1 is precisely the occupied Slater volume after this normalization;
the Gram determinant is an additional genuine factor of the original
stationary exponent and cannot be silently deleted. The same statement
applies to D_0. No division by any zero of the bare vacuum density occurs.

For positive definite A_i write X=A_0^{-1/2}(A_1-A_0)A_0^{-1/2}.
If its operator norm <= η<1 and its trace norm <= τ on the actual common
coarse patch, then
  |log(D_1/D_0)| <= τ/[2(1-η)].
Proof: det A_1/det A_0=det(1+X), eigenvalues x_j real, |log(1+x_j)|
<=|x_j|/(1-η). In particular a volume-independent weighted trace bound
gives exactly a volume-independent two-sided determinant ratio, even if
min eigenvalue A_0 shrinks. Do not replace it with an unweighted trace
bound unless the actual compressed overlap lower margin is uniform.
A more general path A_s>0 uses
  |log(D_1/D_0)| <= (1/2)∫||A_s^-1/2 (∂_s A_s) A_s^-1/2||_1 ds
by Jacobi trace and the trace norm. It tolerates large local surgeries if
the padded rank remains d along the path; not implied by lattice index
alone. If A_i singular, this relative criterion is unavailable and the
sector-specific masked/cofactor source is still needed.

The original native sign kernel on a genuinely gapped local chart has a
separate trace bound. For self-adjoint finite H_i with spectral absolute
floor g>0, sign(H)=(1/π)∫_R (H-it)^-1 dt, understood symmetric integral.
For difference the integrand is absolutely trace-norm integrable:
  (H_1-it)^-1-(H_0-it)^-1 =
    -(H_1-it)^-1 (H_1-H_0)(H_0-it)^-1.
Thus ||Q_1-Q_0||_1 <= ||H_1-H_0||_1/(2g). If H_1-H_0 is on true
finite local coarse link stencil fixed independently of period, this is
bounded by its finite rank * norm. Padding contributes ||M||_1=4.
All actual curved stationary matrix rows outside local stencil must agree
or have proven summable difference; bare Wilson finite-range alone does
not imply this for the original transported occupied H+C0. Also a gapped
kernel H does not imply the compressed A_i have a volume-independent
gap; the physical massless free sector is the opposite example.

The intended next physical analytic bound is therefore the same actual
weighted source
   ||A_0^-1/2 P(Q_1-Q_0+M)P A_0^-1/2||_1,
or divided along an actual chart path after padding. A local kernel
perturbation and actual decay estimates must be inserted with the actual
low modes/physical resolvent, not a separately chosen inverse. This is
a precise relative-volume cancellation target for U15/U17, not another
absolute S.reduced floor. The normalized marked bracket, original
stationary scalar/lower factors, nonzero probability of this same
reference patch under the actual common transported history and the
actual continuum pair/vac relative ratio remain separate. No score.

## The original vacuum point estimate actually removes the inverse-volume loss
The original MagneticSource/TwistDensity.lean theorem vacuum_chart gives
FlatControl of the actual d=VacuumTime.band, not an ideal free independent
matrix. In TwistSlope.lean, FlatControl.site is
  ||u(x)|| <= C_D ||bandDirac(d.F)u||, C_D=2*pointCost(vacuumD).
BandData.band_graph identifies d.F literally with the orthogonal
projection Q_0 onto occupied d.F, and BothTrials.band_plus gives
||bandDirac(d.F)u||=||Q_0 u|| for u in P=physicalPlus. TwistRank.flat_rank
and flat_no_kernel identify full d rank/no missing. Therefore on P
  ||u(x)|| <= C_D ||A_0^(1/2)u||.
Taking u=A_0^-1/2 v shows every fixed site read of the actual inverse
square root has operator norm <=C_D; in the fixed finite spin/color
coordinate system each scalar basis column has norm <=C_D by self-adjointness.
Consequently for any actual full matrix E,
  ||A_0^-1/2 P E P A_0^-1/2||_1 <= C_D^2 sum_{i,j}|E_ij|,
where i,j are all actual slots. This follows by expanding E into genuine
basis rank-one matrix units: the trace norm of |a><b| is ||a|| ||b||.
No need to assume a uniform lower physical gap or replace the actual
vacuum by a separately selected Fourier inverse. In the fixed finite
coarse chart, this bound is uniform in period if the input E has genuinely
uniform full slot ℓ1 norm. A weighted kernel bound per row only gives a
volume factor and is insufficient. If E is built by a true localized
operator-valued difference, with decaying rows/columns away from the
same finite surgery support, absolute whole matrix sum pays this estimate.
The rank-four augmentation M itself must have such a signed/localized
estimate or another direct weighted bound: mere rank4 is not enough.

Similarly for an actual graph stationary C0 local signed source correction,
its whole matrix sum difference is needed, not a frozen pointwise price.
D01 low-tail remains necessary for arbitrary interacting vacuum history.
This original exact FlatControl supplier does pay the weighted local
inverse step on the selected original flat vacuum chart. It does not show
that the specific original magnetic marked chart lies in a bounded local
patch perturbation of that vacuum (in fact current magnetic reference
has globally differing twist seam), nor that its four missing modes
are ℓ1-localized at fixed coarse size. This is a concrete new use of
the existing original source estimate to avoid an extensive bound.

## Both original endpoints give inverse point price; no small X needed
The actual marked PointBand.point_complement gives for u in missing^perp
  ||u_x|| <= complementCost(D,s)||bandDirac(d.F)u||.
NativePair.native_pair gives actual rank-four missing M and the lower
ε/(192n) on P∩missing^perp, and BandData identifies F with the orthogonal
projection. Let A1=P(Q1+M)P as above. Split u∈P into u'= (1−M)u and
u_m=Mu. Actual Q1 u_m=0. The original marked point_complement plus
band_plus yields ||u'_x||≤C1||Q1 u'||. The trivial ||u_m(x)||≤||u_m||
already suffices (point_missing is even sharper O(n^-2)).
Since ||A1^(1/2)u||²=||Q1u'||²+||u_m||², Cauchy gives
  ||u_x|| ≤ sqrt(C1²+1) ||A1^(1/2)u||.
Thus both original A_i have actual inverse-square-root coordinate rows
bounded uniformly. The auxiliary convex path A(t)=(1−t)A0+t A1 stays
positive definite and dimension d without requiring a physical topology
interpolation. It is only a proof of determinant comparison. For t≤1/2,
A(t)≥A0/2 implies A(t)^-1≤2A0^-1, so each
||A(t)^-1/2 e_i||²≤2 C0². For t≥1/2 use A1 similarly. Jacobi trace gives
  |log(D1/D0)| ≤ (C0²+C1²+1)/2 * sum_{i,j}|(Q1−Q0+M)_ij|.
Indeed integrated half-intervals cancel the factor2 in each squared
row bound, then the determinant square supplies 1/2. This is
volume-independent if the actual whole entry difference is uniformly
summable, and imposes NO small perturbation operator norm condition.
There is still no assertion that the actual globally twisted reference
difference is summable: at present this exact source condition is open.
The original measuredPair missing vectors may be delocalized; rank4 alone
does not pay their full matrix sum. Original bare gauge/Gram/scalar
normalization and literal marked-vacuum comparison still required.

### Seam clarification
CoverSeam.seam applies the SAME fixed gamma(wind) to actual raw A in both
periodic reference and vacuum, so no assertion of different w₂. GridLift
reference ε n uses modelLink and its resulting absorbed physical forward
rotation differs globally from the flat absorbed vacuum. Same fixed
boundary twist is not a certificate of same p₁ or compact local chart
agreement. The obstruction above is lack of literal localized whole
graph difference, not an asserted different fundamental seam prescription.

## The original H+C0 graph Gram correction is already uniformly paid
In original BandData.Band, H is an orthogonal projection, HC0=0 and
C0 H=C0, and C0 row/column weighted at most b with w>=1. Schur gives
||C0||op≤b. Band.small is
  2b+b²+(A+b)*(b²/(1−b²))*(A+b) ≤ B n^-2,
all summands nonnegative by the original ha/hb/hb', so b≤B/(2n²).
Take the actual normalized ordered input L spanning occupied H (as in
OrderedReading). For the transported frame T=(H+C0)L, we have
T* T=I+L* C0* C0 L by HC0=0 and H L=L. This true Gram G has eigenvalues
in [1,1+b²]. The normalized actual occupied frame is T G^-1/2, and
the original Reading matrix is its plus cross matrix times G^1/2;
hence original positive determinant D_orig= D_orth sqrt(det G).
Because m≤6n^4 at both actual endpoints,
  0≤log sqrt(det G)≤(m/2) b²≤3 B²/4.
The m=6n^4 (vacuum) and m+4=6n^4 (marked) are original TwistRank.flat_rank
and NativePair.native_pair plus reading_size. This proves exact ratio cost
of the original preimage Gram factor is bounded by
3(B_vac²+B_mark²)/4 (even max would suffice). These chart B parameters
are fixed original constants, not per-period adjustable. Thus the prior
Gram caveat is discharged deterministically in the original source,
not a missing physical global determinant factor. The independent original
stationary scalar exp(w) still requires common actual normalization, and
the full whole-entry magnetic-vacuum graph difference remains unproved.

Strict exact receiver 2 modules/6 reports: OriginalNativeGraphCorrection944
and OriginalNativeGraphGram944 import original BandData. Source SHA
bff52bf333faaca5ba705ed3b79328e6ff272a6a9643415b772db8b602bd41a9
both #1491 original and exact donor b7_nativeband_exact. LEAN_PATH must
put b7_nativeband_exact first, then u13_probe_author, then common
mathlib/continuum donor. Strict first graph-correction run had wrong path
and could not find NativeMagneticActualCoercivity947. Second donor-first
run EXIT0. Gram first run only warningAsError for unused NeZero; added
explicit omit, strict second EXIT0. Logs final successful. Exact math
relative determinant and log Gram bounds source-level, not presently
Lean formalized. Strict code proves original Band.small to 2b floor;
actual weighted row/col Schur; extensive m b²/2 bound; literal original
graph read Gram and norm square. No new gate grade.
