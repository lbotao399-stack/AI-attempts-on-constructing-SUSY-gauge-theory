# Inverse energy moments of the curl before the gap argument

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, after D08, D09 and F05.
Li Botao, operator. OpenAI Codex GPT-6 /root.
Input main **0859053e07c8f1e111c2eaa049679992c654756a**.
Companion to [Common cutoffs](gap_common_cutoffs_dec27.md),
blob **0025c1815d71630ecba938f02d25c208ba1d3056**.

## Statement

On the common full-measure family of sectors in that note, write
$H$ for the sector Hamiltonian and $P_b=1_{[0,b]}(H)$.
Fix a finite spanning list of the cubic curl $C$ including the
adjoints and all Cartesian components of the real hook $D$. Put
$$
 \mu_F(S)=\sum_i\|P(S)F_i(0)\Omega\|^2,\qquad F=C,D,
$$
using the translation spectral projection $P(S)$. Here and below
point columns are restricted to bounded energy before taking their
norms. Polynomial bounds give consistent measures on such sets.
Let $E=p^0$, $M=\sqrt{p^2}$ on the closed forward cone. There is
$b_0>0$, independent of the sector, for which
$$
 \boxed{\displaystyle
 \sup_\lambda\int_{0<E\le b_0}
 E^{-9}(E/M)^\alpha\,d\mu_{C,\lambda}<\infty,\qquad
 \sup_\lambda\int_{0<E\le b_0}
 E^{-10}(E/M)^\alpha\,d\mu_{D,\lambda}<\infty
 \quad(0\le\alpha<4).}                                        \tag{1}
$$
Both measures vanish on the null cone, including the origin.
In particular the sums of the **squares** of the normalized
vacuum norms on ordinary dyadic energy bands are uniformly
bounded. The same is true on nested low intervals. The proof
of (1) uses no positive spectral threshold, no smallness of a
compressed operator relative to its coarse bound, and no
limiting representation. We give the implication to the
operator argument separately at the end.

The estimate is conditional on exactly the setting of Common
cutoffs, Result and inputs. Keep one selected massless adjoint
Majorana half-overlap theory on periodic SU(2) links, with the
given collar, original positive-exponent orientation, all four
spin axes antiperiodic, all saturations, trivial imposed center,
zero angle and the common physical vacuum denominator. Use
the cutoff limit at fixed period and the selected period limit,
with the November hypotheses and the almost-every-coupling
selection in [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md).
The assertion is for each such theory separately.

In the proof of (1) use only the following earlier inputs.

* [Uniform §1](../overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md)
  **a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052** for the common
  estimates, locality, spectrum, field covariance, vacuum and
  charge actions and $|v|=\sqrt{\xi}>0$, including its stated
  Nonvanishing and construction hypotheses.
* [Energy norm (5), (6), (20) and §6](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md)
  **f372b94642123f4cdaf66743b9c0386515359e29** and
  [Descent (1)–(9) and §§2–5](gap_separated_descent_dec27.md)
  **a046b43518cbd0b8e5e67475ab84aad0e2a076db** for the local
  subtraction, the equal-time product estimate, the rescaled
  bounds at separation one and the finite recovery of the curl.
* [Curl §§1–3](gap_curl_locality_dec27.md)
  **245ece04edc5cc37323482d22c8e54d2e7b28239** through the
  non-strict estimates (7)–(9). In particular
  $\mu_C(E\le b)\le C_0 b^9$ for small $b$. Use both
  orientations. No strict vacuum estimate from Curl is used.
* [Sector (3)–(4)](gap_sector_dec27.md)
  **83446d92ef8b538238f644477c7d1870041ae275** for the
  finite polarization of $D$ by charge variations of the
  two curls, with the stress and axial coefficients there.

The two improvements are to retain the invariant mass in the
estimate on a boosted cap, and to sum on disjoint timelike
bands **after** taking the two angular derivatives of a fixed
local vacuum vector.

## 1. A bound that keeps the invariant mass interval

Here is a general measure calculation. Write $\mu$ for the
sum of the positive measures of a finite covariant array.
Assume for every downward boost $\Lambda_{n,u}$ of rapidity
$\log n$ along a unit axis $u$, $n=1,2,4,\ldots$, that
$$
 \mu(S)\le A n^q\mu(\Lambda_{n,u} S),\qquad
 \mu(E\le b)\le C_0 b^p\quad (0<b\le r_0),\qquad p>q+2,\quad q\ge0.
                                                               \tag{2}
$$
In the first inequality it suffices that each inverse field
matrix entry has squared modulus at most $c n^q$. Unitarity
on the vacuum columns followed by Cauchy–Schwarz gives
$A=c m^2$ for $m$ slots, enlarged to at least one. Borel sets
of bounded energy suffice. A redundant but fixed array is
allowed. Write
$$
 A(s)=\{s/2<M\le s,\ E\le 3s\}.
$$
For $b=2^k s$ we claim
$$
 \mu(s/2<M\le s,\ E\le b)
 \le B\,2^{(q+2)k}\mu(A(s)),\qquad
 B=\frac{16A}{1-2^{-q-2}} .                                    \tag{3}
$$

For $E\le s$ use the identity. For $ns/2<E\le ns$ with
$n=2,4,\ldots,2^k$, cover the unit sphere by chordal balls
of radius $1/n$. At most $16n^2$ suffice, by a maximal
$1/n$-separated set. Balls of radius $1/(2n)$ have disjoint
interiors and area $\pi/(4n^2)$ each, by integrating the
area of a spherical zone. Choose the boost axis from this
cover in the direction of $\mathbf p$. In this range
$\mathbf p\ne0$, and
$$
 E-|\mathbf p|=\frac{M^2}{E+|\mathbf p|}\le\frac{2s}{n},
 \qquad |\mathbf p|-u\cdot\mathbf p\le\frac{s}{2n}.
$$
The new energy is therefore bounded by
$$
 \frac n2(E-u\cdot\mathbf p)+\frac{E+u\cdot\mathbf p}{2n}
       \le (1+1/4+1)s\le3s .
$$
The mass interval is unchanged. On each piece apply (2)
to that piece, then enlarge its image only to $A(s)$.
Subadditivity and a geometric sum give (3).

The null part vanishes directly. On $M=0$, $E\le b$, the
same cover at a single arbitrarily large $n$ gives boosted
energy at most $2b/n$, also at zero. The upper bound is
$16 A C_0 2^p b^p n^{q+2-p}$ for large $n$. Let $n$ tend
to infinity. In particular no point at the vertex needs
a disintegration formula.

For $b_j=b_0 2^{-j}$, $3b_0\le r_0$, put
$u_j=b_j^{-p}\mu(A(b_j))$. The useful form of (3) is
$$
 b_j^{-p}\!\int_{0<E\le b_j}(E/M)^\alpha\,d\mu
 \le 2^\alpha B\sum_{k\ge0}
      2^{-k(p-q-2-\alpha)}u_{j+k}.                               \tag{4}
$$
Indeed the mass intervals for $s=b_{j+k}$ partition
$0<M\le b_j$ and on the $k$-th interval $E/M\le2^{k+1}$.
In particular $\sup u_j<\infty$ by (2). With $\alpha=0$,
taking only $k\ge k_0$ bounds the normalized mass of
$M\le 2^{-k_0}b_j$ by a constant times $2^{-k_0(p-q-2)}$.
The same calculation works for any initial $b\le r_0/3$.

If $\sum u_j$ is bounded, sum (4) over $j$ for
$\alpha<p-q-2$. On $b_{j+1}<E\le b_j$ use
$E^{-p}\le 2^p b_j^{-p}$. This proves the corresponding
inverse energy moment, with cost at most
$2^{p+\alpha}B/(1-2^{-(p-q-2-\alpha)})$ times $\sum u_j$.
It remains to bound **only** the timelike terms $u_j$.

The exponent in (4) has an endpoint obstruction at the
level of positive measures. For example take $p=9,q=3$
and the density on the timelike cone
$$
       E^3 M^2(1+|\log M|)^{-2}\,dE\,d^3\mathbf p.
$$
The boost changes only the factor $E^3$ in this invariant
volume expression, by at most $n^3$ in either direction.
Scaling gives the coarse bound and $u_j\le C/(1+j)^2$ for
$b_0<1/4$. Yet the weighted moment at $\alpha=4$ diverges.
Indeed $d^3\mathbf p=4\pi\sqrt{E^2-M^2}\,M\,dM$ in a
radial integral at fixed $E$, with the bounds put in increasing
order. On $b_j/2<E\le b_j$ and $b_{j+k}/2<M\le b_{j+k}$
for $k\ge3$, the weighted integral is bounded below by
$c/(1+j+k)^2$. Their double sum diverges. This example
concerns (2)–(4) only. It makes no claim about local fields or
the selected gauge theory.

## 2. Summing the angular estimate

Let $\psi=A\Omega$ for an odd localized operator with a fixed
compact smooth time smear. It suffices here to have a vector
on the vacuum and its adjoint vector. Denote the spatial
rotation representation by $U$ on the compact group
$G=\operatorname{Spin}(3)$ with probability Haar measure.
Take the words $J^\beta$ of lengths zero through two in
three generators. Assume $\psi$ has two continuous rotation
derivatives and, for every such word,
$$
 \nu_\beta(\mathbb R\times B)
 =\|P(\mathbb R\times B)J^\beta\psi\|^2\le C |B|                 \tag{5}
$$
for Borel sets of spatial momentum. We verify these hypotheses
for the required local vectors in §3.

Fix positive $s_j=s_*2^{-j}$ and allow any sublist. Let
$W_j$ be Borel sets in the forward cone with
$$
 s_j/2<M\le s_j,\qquad E\le L,\qquad
             |\mathbf p_{\perp,j}|\le L s_j ,
$$
relative to any chosen axes. Then
$$
              \sum_j s_j^{-2}\|P(W_j)\psi\|^2\le C_L .           \tag{6}
$$
All constants use only the fixed costs in (5) and $L$.
To see this, evaluate $g\mapsto P(W_j)U(g)\psi$ at the
identity. Sobolev evaluation on the three-dimensional compact
group gives
$$
 \|P(W_j)\psi\|^2
 \le C_G\sum_{|\beta|\le2}
       \int_G\|P(W_j)U(g)J^\beta\psi\|^2\,dg .
$$
For completeness, take a smooth cutoff in a coordinate ball,
equal to one near the identity. Fourier inversion followed by
Cauchy–Schwarz with weight $(1+|\zeta|^2)^2$ costs
$\int_{\mathbb R^3}(1+|\zeta|^2)^{-2}d\zeta<\infty$.
Plancherel gives the sum of the squared norms of derivatives
through order two. The coordinate derivatives on this compact
support are bounded combinations of products of the vector
fields along $g\exp(tJ)$, including lower orders. The Haar
density is bounded below there. The argument applies to
scalar products with an arbitrary unit vector, with the same
constant, which gives the Hilbert-space assertion.

By covariance the integrals are the averages of
$\nu_\beta(g^{-1}W_j)$. For a fixed nonzero spatial momentum
the fraction of directions allowed by the transverse
restriction is at most
$\min(1,L^2 s_j^2/|\mathbf p|^2)$. This follows from the
area of the two caps, using $1-\sqrt{1-x}\le x$ on $[0,1]$.
The spatial origin has zero measure by (5). The energy bound
and the **same** mass interval survive the rotations.
Divide by $s_j^2$ and sum. The mass intervals are disjoint,
so the result is at most
$$
 C_G L^2\sum_{|\beta|\le2}
    \int_{|\mathbf p|\le L}|\mathbf p|^{-2}\,d\nu_\beta(p)
 \le C_G L^2\sum_{|\beta|\le2} 4\pi C L .
$$
This proves (6). The derivatives are taken on the
unprojected vector. The sharply cut $P(W_j)$ is on the
left throughout. No regularity under rotation of a sharp
aperture or locality of a projected field has been used.

## 3. Rotation derivatives of the time-smeared vectors

We give details for the regularity needed in (5). All
localization radii in this section refer to the units in
which the compact time smear is taken. The inputs to (6)
will be point fields, separated products, and one finite-part
segment, with finitely many charge variations. They are odd
when (5) is applied.

For point fields at the spatial origin the spin multiplet
is finite and rotations preserve the time test. For products
at a fixed separation bounded away from zero, a rotation
derivative differentiates the slot coefficients or the
positions. A derivative of a position is a translation
commutator times the derivative of its position vector.
The energy bounds of Descent §3 hold with any fixed number
of translations or variations. These facts give continuous
strong derivatives on the vacuum. One can first keep
finitely many time-transfer boxes in that proof, differentiate,
and then sum the differentiated tails. At separation one
all constants are uniform for the rescaled products in
Descent §4, with Hamiltonian $rH$ and charges $\sqrt r\,Q$
for $r\ge1$. In those units the displacement vectors are
fixed, and the bounds on the rescaled factors are common.
The same estimates hold on the adjoint vacuum.

Here is a verification at the short end of the segment.
Write $a\in(0,1]$ for the separation, and consider the
rotated integrand of the finite part in Descent (7), with
its common time test and any one of the fixed variations.
For the **unsubtracted** product, every fixed rotation
derivative of order $k$ costs at most
$$
                         C_k a^{-B}                              \tag{7}
$$
on the vacuum and the adjoint vacuum. The exponent $B$ can
be taken independent of $k$. To check this last point,
first use the two external bands below $L\ge1$ and the
time-frequency decomposition in Descent §3. On a box
of maximum frequency $K$ the successive intermediate
energies in an ordered product are at most $C(L+K)$.
With low boxes grouped through $K\le C L$, the ordinary
polynomial loss has some fixed degree $B_0$ in $1+L+K$.
Position derivatives caused by rotation have coefficients
$O_k(a)$ for each spatial derivative taken, also for higher
derivatives of the rotated displacement. On these boxes
they add at most $C_k(1+a(L+K))^k$. Indeed the translation
generators on both legs are bounded by their energies.
Spin rotations act in fixed finite-dimensional spaces.
The number of variations is fixed in this argument.

For $K>C L$ and $aK>1$ use the lowering-factor exchange
in that same decomposition. The two kernels are truncated
at times $c a$ for a sufficiently small fixed $c>0$.
The part with both short kernels has zero graded
commutator, including for spatial derivatives of the
factors. Any term with a tail has arbitrary decay in
$aK$. More explicitly a box kernel is $K h(Kt)$ with
$h$ in a bounded Schwartz set. In derivatives of its
cutoff the factors $a^{-1}$ are bounded by $K$, and
the support of a tail is $|Kt|\ge c' a K$. A fixed
Schwartz seminorm of that tail costs at most
$C_D K^{B_1}(aK)^{-D}$ for every $D$, with fixed $B_1$.
For differentiated factors one can allow an additional
$K^k$ before multiplying by the $a$ factors. To see the
power count even with the frequency leakage from truncation,
split each truncated transform into unit time-frequency
intervals indexed by $m$. Its supremum, with any fixed
finite number of frequency derivatives, is bounded by
$$
     C_{D,N}(1+|m|/K)^{-N}(aK)^{-D}
$$
for a tail, by integration by parts in $Kt$, and with
$D=0$ for the full or short kernel. Smooth interval
partitions have bounded inverse-transform costs at each
unit interval by the first two derivatives. On such terms
use $L+\sum(1+|m|)$ for all intermediate energies.
The finite number of interval sums costs a fixed power
of $K$. Choosing $N$ after $k$ absorbs the additional
weights in $|m|/K$, giving at most the stated factor
$C_k(1+a(L+K))^k$ times a polynomial of fixed degree and
$(aK)^{-D}$. This also bounds the exchanged tails.
The full lowering factor at the right kills the input
band. This argument uses the same neighborhoods of the
two rotated sites at every rotation.

Sum the remaining boxes through $C(L+a^{-1})$ directly.
Their angular factors cost $C_k(1+L)^k$. Beyond this range
take $D>B_0+B_1+k+10$ enlarged by the fixed counting
powers. The geometric tail costs a fixed power of
$1+L+a^{-1}$ times $C_k(1+L)^k$. For the compact center
time smear on the vacuum, sum the external output bands
$[l,l+1)$ using the arbitrary decay of its Fourier
transform at $l$. The required decay order can depend
on $k$. This proves (7) with a single $B$. The estimates
also justify termwise rotation differentiation at each
positive separation.

Subtract the common local coefficients as in Descent §2.
For the remainder the vacuum norm is $O(a^\delta)$ with
some $\delta>0$, uniformly in rotation. This uses the
energy-norm remainder with the common time test, also for
the fixed charge variations and adjoints. The subtracted
local part belongs as a function of the rotation to a
fixed finite list of matrix coefficients. This follows
from the finite field multiplets and the equivariant
subtraction of Energy norm (20). Its supremum norm as
a vector is at most $C a^{-B}$ by subtraction. Each
fixed derivative has the same bound with a new constant,
by finite-dimensional norm equivalence applied after
pairing with unit vectors. Thus (7) holds for the
remainder as well.

For a derivative of positive order $k\le2$ use local
coordinate differences of step $h=a^{\delta/(2k)}$ and
Taylor order $m-1>k$. The norm is bounded by
$$
 C_m\big(h^{-k}a^\delta+h^{m-k}a^{-B}\big).
$$
Indeed interpolate the Taylor polynomial at a fixed
finite grid scaled by $h$ and differentiate that
polynomial at the center. The Taylor remainder is
bounded by (7) of order $m$. Finitely many smaller
charts suffice. Taking $m$ sufficiently large gives
$C a^{\delta/2}$ for each derivative. The two derivatives
can now be taken inside the convergent remainder integral
with measure $da/a$. All finite parts of the subtracted
local terms are fixed local linear combinations. This
proves the required rotation regularity of the segment.

Finally, for any of these odd fields approximate the
rotation derivatives by finite differences of rotated
localized operators. Their supports stay in a fixed
slight enlargement of one ball. Their vacuum and
adjoint vacuum norms stay bounded by what we just
proved. Curl (2) on the vacuum therefore bounds
the squared norm of each spatial smear by a common
constant times the squared spatial $L^2$ norm of the
test. Pass to the vector limit, use Plancherel and
approximate compact sets by smooth cutoffs in spatial
momentum. This gives (5), including at the spatial origin.
No domain statement for products of angular generators
with an unsmeared point field is required.

## 4. Boosting odd and even columns

In any one system of units above let $t_j=t_* 2^{-j}$,
retaining any indices with $t_j\le 1/3$. Suppose an odd
form $F$ at the origin or on the indicated sites has
weight $h$ in the boost convention of Curl §2. The axis
is one that fixes all offsets. Then
$$
     \sum_j t_j^{-2(h+1)}\|P(A(t_j)) F\Omega\|^2 \le C .          \tag{8}
$$
Here $A(t_j)$ is the timelike set of §1. First boost by
rapidity $\log(1/t_j)$ in the convention
$U_\eta^{-1}FU_\eta=e^{h\eta}F$. Apply $U_\eta$ to the
projected vacuum vector. Since $U_\eta\Omega=\Omega$ and
$U_\eta F U_\eta^{-1}=e^{-h\eta}F$, its norm is $t_j^h$
times that of the column on the transformed set.
This is covariance of the common spacelike restriction
at fixed sites, with spectral projections on the external
legs. No time test has yet been imposed. In either sign
of boost the transformed energy is at most $3$, the
transverse momentum has norm at most $3t_j$, and the
invariant mass interval is unchanged. Use **one** compact
smooth time test with Fourier modulus bounded below on
$[-3,3]$, for instance a nonnegative unit integral test
of sufficiently small support. Its inverse on that band
costs a fixed constant by the spectral theorem because
the input is the vacuum. Equations (5)–(6) give (8).

The same conclusion holds for an even form $F$ of
weight $h$ having the two odd inner variations of
Curl (6). They have weight $h+1/2$. On the original
timelike set, for any unit $\mathbf n$,
$$
  E-\mathbf n\cdot\mathbf p
   \ge \frac{M^2}{E+|\mathbf p|} > t_j/24 .
$$
Expand the null derivative of $F$ by the mixed
supercharge identity. Each outer charge kills the vacuum,
commutes with the joint projections and costs at most
$C\sqrt{3t_j}$. The inverse derivative costs $24/t_j$,
up to the fixed generator normalization. Apply (8)
to the inner variations and use the triangle inequality
in the space of square-summable sequences. The net weight
is $(h+1/2)+1-1/2=h+1$. The assertion also holds for
the adjoint by the conjugate charge identity.

The bound is unchanged up to a fixed constant if the
output at each $j$ is multiplied by an arbitrary bounded
Borel function of momentum with common supremum norm.
For point multiplets of the prescribed types we can use
a fixed finite spanning list of the extremal components
in Curl §2. In particular pure dotted point fields of
spin at least $3/2$ give (8) with $h=3/2$, by using
$t_j\le1$ when their actual weights are larger.

## 5. The timelike series for the two-color descent

On the vacuum the transfer $k$ is exactly the output
momentum. On $A(b_j)$ the Euclidean length of $k/b_j$
is between $1/2$ and $3\sqrt2$. Take $b_0\le1/3$ so small
that $3b_0\le r_0$ and all inverse cosines in Descent §5
are bounded on these bands. Use Descent (9) or Curl (8)
with $R=R_j=(3b_j)^{-1}$,
$$
 2v\cos(k\cdot w/2)a_n=
   \partial_n\left(K_w+\int_1^{R_j} N_r\,\frac{dr}{r}\right)
   +q\left(Z_{w,n}+\int_1^{R_j} M_r\,\frac{dr}{r}\right)
   +\partial_n Y_>-W_{R_j}.                                      \tag{9}
$$
Here $q$ in the identity denotes the dotted variation.
Use the finite recovery of Descent §5 on this compact
annulus. The first gradient for each $w$ drops out. The
remaining coefficients for the curl, including division
by $2v\cos(k\cdot w/2)$, cost at most $C b_j$.
The same finite list of lines, polarizations and spin
components works at every $j$ and in every sector.

Write $P_j=P(A(b_j))$. The following bounds refer to the
norm after taking the curl and dividing by $b_j^{9/2}$.

* The fixed even segment $Z_{w,n}$ has weight two and
  enters with a charge. The resulting bound is
  $C b_j^{-3}\|P_j Z_{w,n}\Omega\|$, square summable by
  (8) for the even field.
* The two derivatives on the $Y_>$ term cost $C b_j^2$
  including the curl. Thus $C b_j^{-5/2}\|P_j Y_>\Omega\|$
  suffices, again square summable.
* The endpoint $R_j^{9/2} W_{R_j}$ is bounded on the
  energy interval through one in units of $R_j H$.
  Its contribution after normalization is at most
  $C b_j$, since $R_j b_j=1/3$.
* For $M_r$, **fix** $r\ge1$. The weight-two form $r^4 M_r$
  and its required variations have common bounds at
  separation one in units of $rH$, $\sqrt r\,Q$.
  There $P_j$ is the projection of $A(t_j)$ with
  $t_j=r b_j$. For precisely the terms with $r\le R_j$
  we have $t_j\le1/3$. Equation (8) gives
  $$
   \left(\sum_{j:r\le R_j}
        b_j^{-6}\|P_j M_r\Omega\|^2\right)^{1/2}
    =r^{-1}\left(\sum_{j:r\le R_j}
       t_j^{-6}\|P_j r^4 M_r\Omega\|^2\right)^{1/2}
    \le C/r .                                                     \tag{10}
  $$
  In the original units the curl and the outer charge
  together supply $C b_j^{3/2}$. Minkowski's integral
  inequality on any finite set of $j$ now costs at most
  $C\int_1^\infty r^{-2}dr=C$ after normalization. The
  integrations are in one sector at a time. The columns
  on bounded bands are continuous at positive separation
  by the product construction. We need no joint measurable
  choice of vectors across sectors.

Summing the finite list and the adjoint calculations gives
$$
              \sup_\lambda\sum_{j\ge0}
        b_j^{-9}\mu_{C,\lambda}(A(b_j)) <\infty .                 \tag{11}
$$
The adjoint current slots are the opposite highest spins
as explained after Sector (3). One can equally take the
adjoint of (9) and use the adjoint local estimates throughout.

For the cubic spinor curl use $p=9$, $q=3$ in (2).
The skew-contracted two spinor slots have determinant
one under the boost. Each of the three remaining slots
costs at most $\sqrt n$ in modulus. A fixed change of
basis to the finite polarization list costs a common
constant. The coarse bound in Curl (9) gives the other
hypothesis of (2). Thus (4), (11) give the first
inequality of (1) for every $\alpha<4$ in its stated range.

For the real hook use Sector (3)–(4), including conjugation
and the real part. On any bounded Borel spectral set $S$
we have
$$
                  \mu_D(S)\le C\int_S E\,d\mu_C .                 \tag{12}
$$
Indeed every vacuum column is a fixed linear combination
of charges applied to the curl columns, since the charges
kill the vacuum. For a charge component use the bound
$\|Q\chi\|^2\le C\langle\chi,H\chi\rangle$ from the
algebra, or sum the band bound on dyadic subbands of $S$
using orthogonality of the charge outputs. Zero energy
is killed. This proves (12) and hence the second inequality
of (1) with the same range of $\alpha$, as well as the
null assertion. Using only the three vector boost slots of
$D$ in (2) would give $p=10$, $q=6$, hence the smaller
exponent $p-q-2=2$ in (4).

## 6. A finite interval of starting scales

Here is the effect on the proof of a common threshold.
Use in addition the operator estimates and Ward argument
of Common cutoffs §§3–7 with their hypotheses. Put
$$
 F_K(\lambda,b)=b^{-9/2}\sum_a
 \big(\|P_{Kb}C_a\Omega_\lambda\|+
           \|P_{Kb}C_a^*\Omega_\lambda\|\big),\qquad K=1,2,\ldots .
$$
By (1) at $\alpha=0$ and the finite list, whenever
$K b_J\le b_0$,
$$
                 \sum_{j\ge J} F_K(\lambda,b_j)^2\le C_* K^9 .    \tag{13}
$$
For fixed $E>0$ sum $b_j^{-9}$ over $j\ge J$ with
$E\le K b_j$. The sum is at most
$(K/E)^9/(1-2^{-9})$. Integrate and use the absence of
mass at zero. This justifies (13) on the nested intervals.
A uniform bound on a sum does not supply uniform convergence
of its tails over a family.

Let $B_\lambda(b)$ be the largest norm of a real hook
component compressed by $P_b$ on both sides. Take the
common tolerance $\tau>0$ and radius of Common cutoffs
(20). There are a **single** positive integer $K$, an
$\eta>0$ and a $j_0$ such that, for every sector and
all $j\ge j_0$,
$$
       F_K(\lambda,b_j)\le\eta
       \quad\Longrightarrow\quad
       B_\lambda(b_j)\le\tau b_j^5 .                              \tag{14}
$$
Otherwise choose a counterexample at $K=i$, $\eta=1/i$,
$j_i\ge i$. Then for every fixed $K$ we have
$F_K(\lambda_i,b_{j_i})\to0$ by monotonicity in $K$.
Apply Common cutoffs §§4–6 and (18) at $E_i=b_{j_i}$.
Their only scale inputs are $E_i\to0$, the small columns
for every fixed $K$ and the estimate (8) of that note
for **any** such sequence. The factorial schedule in its
§2 was used to find a sequence. It is absent from the
operator estimates. We get
$B_{\lambda_i}(b_{j_i})/b_{j_i}^5\to0$, a contradiction.

Increase $j_0$ to put $K b_{j_0}\le b_0$ and $b_{j_0}$
within the common radius. Put
$$
             N=\left\lfloor C_* K^9/\eta^2\right\rfloor .
$$
For each sector (13) gives some $j$ in $[j_0,j_0+N]$
with $F_K(\lambda,b_j)\le\eta$. Otherwise $N+1$ terms
alone would exceed the entire budget. Apply (14), then
Common cutoffs (20), to get $B_\lambda(b_j/2)=0$.
By monotonicity, with
$$
                        d=b_{j_0+N}/4>0
$$
we have $B_\lambda(2d)=0$ for **every** sector in the
common family. Use the final Ward, spectrum and direct
integral steps of Common cutoffs §7. The full projection
through $d$ equals the invariant projection. Every nonzero
joint support point has invariant mass at least $d$.

This supplies a second selection proof with a bound on
the number of unsuccessful tests at one fixed tolerance.
The constants of (14) come from a sequential argument.
This is no numerical lower bound. The conclusion remains
conditional on the earlier continuum construction and
operator inputs. The analytic estimates above are written
arguments. They are separate from any formal rubric score.
