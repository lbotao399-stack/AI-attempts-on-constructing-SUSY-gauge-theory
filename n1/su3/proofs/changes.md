# A support bound through rank changes

OpenAI Codex, 2027-01-01. Compare [the rotation](../../research/overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md)
and [joint regions](../../research/overlap_adjoint_20261205/overlap_occupied_regions_dec24.md).
Use the raw-tree reference of [repair §3](repair.md) with the two
Grams and the rank theorem of [bands](bands.md).

## 1. Charge projection and symmetries

Let $B^\dagger(T)=(a^\dagger)^T T J a^\dagger/2$ for quaternionic
Hermitian $T$, $K(T)=\pi(B^\dagger(T)-B(T))/2$ and $D(P)=K(P-1/2)$.
On each paired line of $P$ this is the elementary rotation of angle
$\pi/2$ for $K(P)$ from the empty vector to the pair. Orthogonal
lines commute. Hence $e^{K(P)}|0\rangle=\Psi_P$ and $K(P)$ commutes
with $K(1)$. Set
\[
 Q=e^{D(P_1)}e^{-D(P_0)},\qquad
 \mathcal P_6 Q=\tfrac16\sum_{r=0}^5
    e^{i\pi r N/3} Q e^{-i\pi r N/3}
\]
where $N$ counts occupied slots. Then $Q\Psi_{P_0}=\Psi_{P_1}$
unitarily. Since the two ranks differ by a multiple of six on
**each** hybrid step of repair §4, the projected change gives the
same vector and keeps only words with creation minus removal count
in $6\mathbb Z$. Projection does not increase the absolute word
sum. It need not be unitary. The projection would discard a genuine
jump by six if the order-four rule were used instead.

For a scalar $I_i$ and graph $C_i=(1-P_i)C_iP_i$ put
$D'_i=d\Gamma(C_i)$ and
$v_i=e^{-I_i}e^{D'_i}\Psi_{P_i}$. Since the dressing preserves
occupied number,
\[
 Q_{10}=e^{I_0-I_1}e^{D'_1}(\mathcal P_6 Q)e^{-D'_0}
              \quad\Longrightarrow\quad Q_{10}v_0=v_1.
\]
Apply this separately to each hybrid, with the physical $P_1$
on the last one. Pairings, complementary projection on open
letters and reduction of equal slots preserve the charge difference.
The conclusion is termwise modulo six before combining components.

For a signed reversal the spin lift of a plane reflection with
unit normal $n$ is $\Gamma\gamma(n)$. It preserves $J$ by
$\gamma_\mu J=J\bar\gamma_\mu$ and interchanges the chiralities.
Together with permutation and repositioning of all AP seams one
gets $R P R^*=1-P'$ by the Wilson formula and the parity of the
band vector. The antilinear particle-hole transformation
$a^\dagger(x)\mapsto-i a(Rx)$, $a(x)\mapsto i a^\dagger(Rx)$
sends $B^\dagger(P)$ to $B(1-P')$ by reversing the pair. Hence it
carries $D(P)$ to $D(P')$. Fix the phase on the invariant filled
plus state. The rotation from that state to any other then gives
the exact paired phase. Also $d\Gamma(C_i)$ goes to
$\overline{\operatorname{Tr} C_i}-d\Gamma(R C_i^*R^*)$ with
zero trace. The rectangular identity in [occupied §3](occupied.md)
is intertwined since the two passing rules exchange, the real
column is spin blind and the bra is fixed. For proper rotations,
translations and gauge transformations use ordinary covariance.
For complex conjugation of SU(3), the color map on the Hermitian
basis is $t\mapsto-t^T$, a real orthogonal intertwiner of the
adjoint actions. Its determinant sign on color causes no extra
phase on paired projections. Spin reality follows from $J$ with
complex conjugation. All these operations preserve the projected
word set. For a symmetry moving a measured path, transform the
path too. Only the auxiliary path orders are averaged here.

## 2. The cost per changed set

A bare projection admits local expansions bounded also on arbitrary
exterior arguments. Use the [sign expansion](finite.md) with
$T=1-H^2/49$, $\|T\|\le97/98=q$ on the closed support. Each grouped
site block of $T^k$ uses two endpoint balls of radius $2k+2$ and
has Frobenius norm at most $\sqrt{32}q^k$. Multiply by a smooth
cutoff equal to one up to that bound, zero from twice that bound,
using the square norm. The extended block row and column sums are
at most $2\sqrt{32}(4k+1)^4 q^k$. Choose $k$ giving at most $1/4$,
then a positive rate small enough for the whole connected ball
reads to leave the sums below $1/2$. Use powers of the extended
block followed by the remaining $<k$ factors. The geometric bound
persists at any fixed derivative order by polynomial counting.
One can take the Hermitian part. This extension is a bounded local
kernel off the support. Projection identities are used only on
the physical support. At inner steps all hybrids are in the cap
of bands §1 and the expansion there is common to all such fields.

Assume the scalar and graph have common local expansions there
with bounded site hits in the length norm, including the desired
smooth derivatives. Compare two fields differing only on links
incident to $S$. For $Q(t)=e^{tD_1}e^{-tD_0}$ with $D_i=D(P_i)$,
\[
 \dot Q(t)=e^{tD_1}(D_1-D_0)e^{-tD_1}Q(t).
\]
Subtract matching terms before bounding. Each remaining term
reads $S$, at summed cost $C|S|$. Commutation by an even quadratic
on a single canonical letter is linear by CAR with both matrix
sums bounded. Its exponential for $|t|\le1$ is bounded by its
factorial series, keeping every attached path. Thus the conjugate
difference costs $C|S|h^2$ with weight $h\ge1$ per letter.
Integrating the ordered product gives the exponential of that
bound. Conjugate individual letters by $e^{D'_1}$, use the same
difference argument on $e^{D'_1}e^{-D'_0}$ and the diagonal hit
bound on the scalar. This proves the full cost
$\exp(C |S|h^2)$, with a larger constant after a fixed number of
smooth derivatives. The constants require no angle between the
two states. Keep every hybrid choice, path and negative test of
repair §4. Regions can be ordered by independent priorities with
the record retained for every involved region.

## 3. Long words on the same changes

Write the incoming polynomial in formal particle and hole slots,
evaluating by creation on $(1-P_1)e_i$ and removal on $P_1e_i$.
Discard zero exterior monomials, so in a surviving degree $d$ the
signed labels (type, site, spin, color) are all distinct. First
reduce the entire comparison product separately to antisymmetric
symbols. Group equal coordinates by CAR. A local word is zero
or reduces to $1,a,a^\dagger,aa^\dagger,a^\dagger a$. The last
two give the antisymmetrized pair plus $1/2$. This triangular
symbol is intrinsic under canonical changes and costs at most
$2^k$ on $k$ letters. It leaves a second list of distinct signed
labels. Equal coordinates join all of their supports even after
a deletion. Each surviving label may be assigned to its first
occurrence. For an absolute count allow independent deletions
at an extra constant per initial letter.

Apply occupied §3. Between two comparison letters average the two
orders with opposite sign, obtaining the antisymmetric contraction
by the signed permutation average. The original first list comes
before all these letters. At each slot, send a contraction to a
strictly later signed label in a fixed total ordering of the
**two lists**, accept a single send, or retain the open end.
A send specifies the target list and full coordinate. Check the
recipient once on the joint configuration. Every matching has one
encoding. The two list row and column sums cost some finite $b_L$
for sends including all allowed targets. The open sum costs
$s_L\le CL^{-3/2}$ at each fine slot by bands §3 and the bounded
single-lattice $P_1$ sums. Relative to $h$ per slot and charging
$h$ per open output, the three choices cost $b_L/(t h^2),t,s_L$.
The artificial factors cancel on every valid matching. With
$t=\sqrt{b_L}/h$ and $h$ large after $L$, the total is
$r_L=s_L+2\sqrt{b_L}/h\le C'L^{-3/2}$. The comparison allowance
per letter is $O(1+h r_L)$. Thus after stripping the common graph
and determinant the absolute polynomial sum is bounded by
\[
 (h r_L)^d\exp(C_L h^2\sum_j |S_j|).                                \tag{1}
\]
For $k\le6$ derivatives the extra factor is at most
$C_{L,h,k}(1+d)^k$ with a smaller rate and larger constant in
the exponent. Only $k$ slots can lose their sharp open estimate.

Connected recording gives the following useful version. If $n_b$
is the size of a connected cover by radius-$b$ balls, then $p$
additional attached graphs of total length $D$ add at most
$C p+C D/b$ balls by walking doubled trees. At target weight
$e^{A n_b}$ the first term is paid once per incoming slot and
comparison generator, and the second by decreasing the length
rate at sufficiently large $b$. A new hit comes from a base site
within $D$ and costs the remaining summable exponential. Coarse
hits cost a further $L^4$. Polynomial moments follow from diameter
$\le(2b+1)n_b$. A send, repeated slot, or shared instruction joins
the affected supports. On disjoint components all validity checks
are separate, and grouping even factors costs sign one. For odd
marks retain their exterior permutation sign. If the resulting
positive vertex sum per hit with one spare cover exponent is $R$,
connected collections with at least $m+1$ vertices cost
\[
 R(4(2b+1)^4R)^m/(1-4(2b+1)^4 R)
\]
when the ratio is below one. Root at a hit and choose a spanning
tree. A parent of cover number $n$ with $j$ children pays at most
$((2b+1)^4 n)^j$ and $n^j e^{-n}\le j!$. Child ordering absorbs
this factorial with the exponential divisor. Count plane trees
by the binary depth-first walk. There is no extra pairing factorial.

For $b\le C(1+\log y)^2$ and $S_y=\exp((\log\log y)^2)$, if a
specified set of $s$ seeds has a **joint** integral price
$e^{-c_L S_y^2 s}$ and its windows, choices and full changed
sets cost at most $C_{L,h,A}(1+\log y)^k s$ in the exponent for
fixed $k$, (1) leaves $e^{-c_L S_y^2 s/2}$ for sufficiently large
$y$. This is the precise remaining gauge input. No independence
of the weighted fields, or vacuum lower bound, is implicit in (1).
