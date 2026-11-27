# Complete Wilson source control for direct physical forest observables

**24 November 2026. Candidate C14 input; the bare-mass scope is explicit.**

For nonnegative bare mass in the common stage-30 interval, this note proves a
cutoff-independent gauge-L1 bound for the **entire** source polynomial of the
specified direct time-first physical forest observable. The gauge integral is the complete compact
Wilson integral, all original spinor and color components remain present, and
every source-saturated kernel coefficient is retained. Arbitrary bounded
spacetime gauge spectators and bounded, gauge-dependent matrices on the fixed
physical source output are included.

The pointwise positivity and domination used here do not hold by this proof
at negative bare mass. The interacting critical mass has not been identified.
Section 8 states exactly what is and is not supplied to the fixed C14 gate.

## 1. Physical matrix, source polynomial and compatible rows

Use the canonical `D_W(m)`, charge matrix `C`, chirality `gamma_5`, and the
oriented full Majorana measure of the stage-30 packet. The real charge matrix
is unitary and skew, `C^2=-1`; it commutes with the real chirality matrix.
The original finite gauge functional is unchanged. Write

\[
 w_m(U)=\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}(C)},
 \qquad
 Z_m=\int e^{-S_W/g^2}w_m(U)\,dU.
 \tag{1}
\]

The positivity proof in
[`positive_mass_contact.md`, section 1](../currents/positive_mass_contact.md)
establishes `w_m>0` for `m>0`, `w_0>=0`, and `Z_0>0` for the declared thermal
boundary conditions. Its elementary matrix input is

\[
 \operatorname{Re}D_W(m)
 =m+\frac12\sum_\mu(T_\mu-1)^\dagger(T_\mu-1)\ge m.
 \tag{2}
\]

Let `F` be a finite matrix of rows on the full original Majorana field.
Its output has a fixed unitary skew charge matrix `C_o` and a real chirality
matrix `gamma_{5,o}`. Require

\[
 \overline F C=C_oF,\qquad
 F\gamma_5=\gamma_{5,o}F,
 \qquad [C_o,\gamma_{5,o}]=0.
 \tag{3}
\]

These are conditions on external source coordinates, not deletions of any
physical component. Any finite list of original rows can be enlarged to meet
them: for each row `f` retain the four rows

\[
 f,\quad\overline f C,\quad f\gamma_5,
           \quad\overline f C\gamma_5.
 \tag{4}
\]

On each such four-row output take `C_o=diag(epsilon,epsilon)`, where
`epsilon` is the existing real two-spinor antisymmetric tensor, and let
`gamma_{5,o}` interchange the first and third rows and the second and fourth
rows. Direct substitution proves (3). The original requested rows and
their ordered coefficients are unchanged inside the enlarged list.

The full finite source polynomial is defined by the original Berezin integral
with the insertion `exp(eta^T F lambda)`, with the original left-source
ordering. Call its ordered coefficient `P_{m,I}(U)` for an output subset `I`.
This is a complementary-Pfaffian-minor polynomial at every field, including
singular ones. For real `t>=0`, its exterior Hilbert norm is

\[
 \|P_m(U)\|_t^2
       =\sum_I t^{|I|}|P_{m,I}(U)|^2.
 \tag{5}
\]

The empty coefficient is `w_m`; every available higher coefficient is kept.
Put `R=F^dagger F`. Conditions (3) imply

\[
 R\ge0,\qquad R^TC=CR,\qquad [R,\gamma_5]=0,
 \qquad F^TC_o=CF^\dagger.
 \tag{6}
\]

In particular both `C(D_W+tR)` and `C(D_W+i t gamma_5 R)` are skew matrices
on the complete original field space.

## 2. Positive real-probe domination, including exact kernels

For `m>0` the physical matrix is invertible. Temporarily write
`G=F D_W(m)^(-1)F^dagger`, a matrix only on the external source output.
Equation (2) gives

\[
 \operatorname{Re}D_W^{-1}
   =D_W^{-\dagger}(\operatorname{Re}D_W)D_W^{-1}\ge0,
 \qquad \operatorname{Re}G\ge0.
 \tag{7}
\]

The source covariance is `G C_o^(-1)` by (6). It is skew, and its singular
values are those of `G`. Unitary congruence of this skew form gives the exact
full exterior-norm identity

\[
 \|P_m(U)\|_t^2
   =w_m(U)^2\det(1+t^2G^\dagger G)^{1/2}.
 \tag{8}
\]

For clarity, a skew two-form with canonical block values `alpha_j` has
Grassmann exponential `product_j(1+alpha_j eta_{2j-1}eta_{2j})`; its squared
norm is `product_j(1+t^2|alpha_j|^2)`. Each skew singular value occurs twice,
which gives exactly the square root in (8). This argument keeps every
monomial, rather than estimating a raw propagator moment.

Accretivity implies the matrix inequality

\[
 (1+tG)^\dagger(1+tG)
  =1+2t\operatorname{Re}G+t^2G^\dagger G
  \ge1+t^2G^\dagger G.
 \tag{9}
\]

The real finite-rank probe has positive oriented Pfaffian for `m>0`:
its real structure is unchanged by (6), and `Re(D_W+tR)>=m` prevents a
zero along the path from `t=0`. The determinant identity therefore gives

\[
 \left[\frac{\operatorname{Pf}(C(D_W+tR))}
              {\operatorname{Pf}(CD_W)}\right]^2
       =\det(1+tG)>0.
 \tag{10}
\]

Taking determinants in (9), and then the positive square roots in
(8)--(10), proves

\[
 \boxed{\displaystyle
 \|P_m(U)\|_t
     \le\frac{\operatorname{Pf}(C(D_W(m)+tF^\dagger F))}
                   {\operatorname{Pf}(C)}
      \qquad(m>0).}
 \tag{11}
\]

All coefficients on both sides are continuous polynomials in the original
matrix entries before the norm is taken. Letting `m` decrease to zero proves
(11) for `m=0` **on every compact field**, including exact kernels and all
their nonzero saturated coefficients. No assumption on the Haar measure of
singular strata is made. The inverse in the derivation is not used as their
definition.

## 3. Monotonicity in a compatible positive majorant

Suppose `R_loc>=R`, and both matrices obey the compatibility conditions (6).
For `m>0`, interpolate by `R+s(R_loc-R)`. The logarithmic derivative of its
positive Pfaffian is

\[
 \frac12\operatorname{Tr}\!\left[
  (D_W+tR+st(R_{\rm loc}-R))^{-1}
                         t(R_{\rm loc}-R)\right]\ge0.
 \tag{12}
\]

The derivative is real by the Pfaffian reality. Its real part is nonnegative
because the inverse of the accretive matrix has nonnegative real part and
`R_loc-R>=0`. This proves

\[
 \operatorname{Pf}(C(D_W+tR))/\operatorname{Pf}(C)
 \le\operatorname{Pf}(C(D_W+tR_{\rm loc}))/\operatorname{Pf}(C).
 \tag{13}
\]

Continuity proves the same at `m=0`. The majorant is used only in this
estimate; the physical measure and the source polynomial on the left remain
the original ones.

## 4. A time-local probe has a uniform partition-ratio bound

Assume `R_loc` is block diagonal in lattice time. Its block at time `n`
depends only on that slice's spatial links, is positive and compatible as
in (6), and is gauge covariant. Its full quadratic insertion on that slice
is consequently gauge invariant. Suppose the explicit bound

\[
 \sum_n\sup_{U_n}\operatorname{Tr}R_{{\rm loc},n}(U_n)
       \le B_F
 \tag{14}
\]

holds. The symbol `B_F` denotes exactly this trace budget; it is independent
of the number of time slices and fine sites for the applications below.

The exact source map and its full-row constant in
[`physical_resolution_transfer_bound.md`, section 2](physical_resolution_transfer_bound.md)
bound the mapped degree-`r` polynomial by `(sqrt(18145)/9)^r` times its
projective exterior row norm. The skew matrix `C R_{{loc},n}` has trace norm
`Tr R_{{loc},n}`. Its two-form decomposition and the terminating exponential
therefore imply

\[
 \left\|\widehat{
  \exp[-\tfrac t2\lambda^TC R_{{\rm loc},n}\lambda]}\right\|
 \le\exp\!\left[
   \frac{18145}{162}\,t\operatorname{Tr}R_{{\rm loc},n}\right].
 \tag{15}
\]

Every coincident polynomial is mapped as a whole. Every temporal slice
insertion in (15) is gauge invariant, even when individual rows used to
describe it are colored. The normalized physical trace inequality therefore
gives

\[
 \boxed{\displaystyle
 \frac1{Z_m}\int e^{-S_W/g^2}
   \frac{\operatorname{Pf}(C(D_W(m)+tR_{\rm loc}))}
        {\operatorname{Pf}(C)}\,dU
 \le \exp\!\left(\frac{18145}{162}\,tB_F\right),
 \quad 0\le m\le\frac1{2592}.}
 \tag{16}
\]

This is a ratio on the same physical Hilbert space and with the same full
gauge integral. No trace over intermediate charged sectors appears.

Combining (11), (13), and (16) proves the central estimate

\[
 \boxed{\displaystyle
 \frac1{Z_m}\int e^{-S_W/g^2}\|P_m(U)\|_t\,dU
       \le\exp\!\left(\frac{18145}{162}\,tB_F\right).}
 \tag{17}
\]

Thus for **every** bounded measurable spacetime gauge function `O`,

\[
 \boxed{\displaystyle
 \left(\sum_I t^{|I|}
 \left|\frac1{Z_m}\int e^{-S_W/g^2}O(U)P_{m,I}(U)\,dU\right|^2
       \right)^{1/2}
 \le\|O\|_\infty
            \exp\!\left(\frac{18145}{162}\,tB_F\right).}
 \tag{18}
\]

No factorization of `O` into slice functions is required. This removes the
arbitrary-gauge-spectator limitation of the signed trace bound alone.
For any measurable retained gauge map, disintegration and the triangle
inequality also bound the gauge-L1 norm of the conditional source measure
after integration over the retained gauge marginal. A supremum of normalized
conditional source ratios at individual retained gauge configurations is a
different assertion and is not made.

## 5. A direct time-first physical forest source supplies the majorant

Consider one physical four-dimensional cube of side `R`, containing `b=R/a`
fine sites in each direction. Define an original physical source by averaging
all `b^4` fine spinors after transport along the direct increasing-coordinate
path with time first. Its physical normalization is

\[
 F\lambda=a^{5/2}R^{-4}
              \sum_{n,x\ {\rm in\ cube}}
                    \operatorname{Ad}(\text{forest path})\lambda(n,x).
 \tag{19}
\]

This is the physical average of the original field. There are twelve output coordinates, all four spinor
and three adjoint-color components. The antiperiodic temporal sign, if the
chosen patch crosses the seam, is included in the corresponding transport.

Use the increasing-coordinate forest with time coordinate first. Its path
from the cube root to `(n,x)` has a temporal part at the fixed spatial root
followed by a spatial path entirely in the slice `n`. Thus its transport
factors into a unitary output matrix `W_n`, possibly depending on several
times, and a slice-local spatial map `S_n`. Precisely,

\[
 F=a\sum_n W_n S_n,
 \qquad
 S_n\lambda_n=a^{3/2}R^{-4}
       \sum_{x\ {\rm in\ slice}}\operatorname{Ad}
                    (\text{spatial forest path})\lambda(n,x),
 \qquad S_nS_n^\dagger=R^{-5}\mathbf1_{12}.
 \tag{20}
\]

Each `S_n` is understood as a row map supported on its own time slice.
Weighted Cauchy--Schwarz, with positive numbers `b_n`, yields

\[
 \left\|a\sum_nW_nS_n v_n\right\|^2
 \le\left(a\sum_n b_n\right)
             \sum_n\frac a{b_n}\|S_n v_n\|^2.
 \tag{21}
\]

Choose `b_n=R^(-5/2)`. There are `R/a` slices, so (21) gives the compatible
time-local majorant and its **exact** trace budget

\[
 \begin{aligned}
 F^\dagger F&\le R_{\rm loc},
 &R_{{\rm loc},n}&=aR\,S_n^\dagger S_n,\\
 \sum_n\operatorname{Tr}R_{{\rm loc},n}
 &=\frac Ra\,aR\,(12R^{-5})
 &=\frac{12}{R^3}.
 \end{aligned}
 \tag{22}
\]

Every original fine field in the cube occurs in (19); no singular-value or
momentum restriction is used. The Majorana compatibility follows because
the forest transports act trivially on spin and orthogonally on the real
adjoint colors. The local quadratic probe is invariant under the actual
spatial gauge transformations.

Substitution in (17) gives, for the complete source polynomial of this
physical block,

\[
 \boxed{\displaystyle
 \frac1{Z_m}\int e^{-S_W/g^2}\|P_m(U)\|_t\,dU
 \le\exp\!\left(\frac{36290}{27}\frac{t}{R^3}\right),
 \qquad 0\le m\le\frac1{2592}.}
 \tag{23}
\]

For finitely many physical blocks, add their positive majorants; their trace
budgets add as `12 sum_j R_j^(-3)`, including overlapping cubes. Constants
depend on the specified physical source family, never on the number of fine
sites in those cubes.

These rows can be inserted as original spectators before the existing
scale-three blocking, and C05--C06 transport their complete polynomial exactly.
Every induced contact needed to recover the same original coefficients is
therefore retained. No original source is replaced by a coarse coefficient.

**Path distinction:** the actual repeatedly composed `Q_b` of stage-30 section 5
is a product of scale-three forests. Its hierarchical path can interleave
spatial and temporal segments, so it need not equal the direct time-first
path in (19). Equations (20)--(23) have not been proved for that general
hierarchical path. This note neither substitutes (19) for the actual blocking
map nor claims a source comparison between these two different averages.
[The explicit two-step path example](forest_path_interface.md) proves that
this distinction already occurs on an allowed compact Wilson configuration.

## 6. Physical profiles and arbitrary bounded output coefficients

The same argument works for a row family with
`F=a sum_n W_n S_n`, where the `W_n` are unitary and the compatible slice
maps satisfy `Tr(S_n^dagger S_n)<=h_n^2`. Choosing `b_n=h_n` in (21), with
zero rows omitted only from this external summation, gives

\[
 B_F\le\left(a\sum_n h_n\right)^2.
 \tag{24}
\]

For ordinary physical spatial test profiles, `h_n` is their complete
spatial physical L2 row norm (or Hilbert--Schmidt norm for several outputs).
Equation (24) is thus the squared physical L1-in-time, L2-in-space seminorm.
It covers the original fixed forest transport of arbitrary deterministic
physical profile shapes, not only the constant block average.

Let `M(U)` be any matrix on the fixed physical source output, depending
arbitrarily on all spacetime gauge links and satisfying `||M(U)||<=L`.
Then `(MF)^dagger(MF)<=L^2 F^dagger F`. If this requested source list is not
already compatible with (3), enlarge it by (4). Since `R_loc` is compatible,
the enlarged Gram matrix is bounded by `4L^2 R_loc`. Equations (17)--(18)
therefore apply with `B_F` replaced by `4L^2 B_F`, while retaining all the
original requested coefficients.

This includes fixed-physical-resolution spatial and temporal clover curvature
matrices on the finite coarse output: their norm is bounded by the elementary
compact-link estimate with powers of the fixed `R^(-2)`. It also includes
arbitrary bounded gauge-dependent output test matrices and all bounded
spacetime gauge spectators. The coefficient need not act on one time slice;
the **majorant**, rather than that coefficient, is time local.

For the finite external source tags of C10, the exterior coefficient l1 norm
is bounded by (18) and Cauchy--Schwarz. With tag weights `rho_j`, one may use

\[
 \sum_I\Bigl(\prod_{j\in I}\rho_j\Bigr)|c_I|
 \le\prod_j(1+\rho_j^2/t)^{1/2}
       \left(\sum_I t^{|I|}|c_I|^2\right)^{1/2},\qquad t>0.
 \tag{25}
\]

The number of physical source tags is fixed and arbitrary. Hence (17) supplies
the corresponding complete source-tag norm after the full gauge integral,
with no hidden dependence on the cutoff. The full conditional background
activity norm and its scale induction remain distinct problems.

## 7. The exact reduction that survives at negative bare mass

For arbitrary real `m`, the Hermitian matrix `gamma_5 D_W(m)` gives an exact
formula for the same complete source norm. At invertible fields put
`H=gamma_5 D_W(m)` and `K=F H^(-1) F^dagger`. Then `K` is Hermitian,
`G=K gamma_{5,o}`, and the determinant identity gives

\[
 \boxed{\displaystyle
 \|P_m(U)\|_t
   =\left|\frac{\operatorname{Pf}
       (C(D_W(m)+i t\gamma_5F^\dagger F))}
                      {\operatorname{Pf}(C)}\right|.}
 \tag{26}
\]

Indeed `G` and `K` have the same singular values, and
`|det(1+i tK)|=det(1+t^2K^2)^(1/2)`, which is exactly the factor in (8).
Polynomial continuity extends (26) through every kernel at every real mass.

Equation (26) does **not** bound its absolute probe partition ratio by a
signed thermal trace when `m<0`. At `t=0` that ratio already contains
`integral exp(-S_W/g^2)|w_m| / Z_m`. The positive integrated thermal
normalization alone gives no cutoff-uniform estimate of this ratio.
The accretive monotonicity (9), (12) is not available at negative mass.

There is an explicit counterexample to extending the **real-probe
domination** (11) to the negative half of the common interval. It uses the
actual complete Wilson lattice, not an arbitrary skew matrix. Take a
`3^4` periodic gauge lattice, `a=1/3`, and one physical cube of side `R=1`.
All spatial links and all nonseam temporal links are the identity. At every
spatial point the temporal seam link is the fundamental matrix `i sigma_3`.
Every plaquette is the identity. Combining its adjoint action with the
antiperiodic spin sign makes the first two adjoint colors periodic in time;
the third remains antiperiodic. Keep all three colors and all four spinors.

Let `F` be the complete twelve-row direct block average (19). Its coefficient
at each of the 81 fine sites is `sqrt(3)/27`; its forest paths inside the
fundamental cube meet no seam. On the constant four-spinor subspace of each
of the first two colors,

\[
 D_W(m)v=mv,\qquad F^\dagger Fv=\frac13v.
 \tag{27}
\]

Set `m=-1/2592` and `t=1/864`. Then

\[
 (D_W(m)+tF^\dagger F)v=0
 \tag{28}
\]

on those eight original directions, so the real probe Pfaffian is zero.
The original physical matrix is nevertheless invertible. Its full oriented
Pfaffian, including **every** momentum, spinor and color, is

\[
\begin{aligned}
 w_m={}&
 \prod_{k=0}^{4}
   \left[(m+\tfrac32k)^2+\tfrac34k\right]
                     ^{\,2\binom4k2^k}\\
 &\times\prod_{k=0}^{3}
   \left[(m+\tfrac{3k+1}{2})^2+\tfrac{3(k+1)}4\right]
                     ^{\,2\binom3k2^k}\\
 &\times\prod_{k=0}^{3}
   \left[(m+\tfrac{3k+4}{2})^2+\tfrac{3k}4\right]
                     ^{\,\binom3k2^k}.
\end{aligned}
 \tag{29}
\]

The first product is the two periodic colors. The last two products are
the third color's two temporal momenta with cosine `1/2` and its one temporal
momentum with cosine `-1`. The spatial momenta have cosine `1` or `-1/2`.
The exponents count all `243` color-momenta, and the polynomial degree is
`486=6*81`, the full Majorana degree. Its leading coefficient is one, fixing
the orientation. Every factor is strictly positive at the stated negative
mass. Thus

\[
 \|P_m(U)\|_t\ge w_m(U)>0,
 \qquad
 \operatorname{Pf}(C(D_W(m)+tF^\dagger F))/\operatorname{Pf}(C)=0.
 \tag{30}
\]

This disproves the proposed extension of (11) even with a positive original
Pfaffian and the complete physical block output. Continuity gives the same
strict inequality in a neighborhood of this configuration. It is an
obstruction to this real-mass-probe argument, not a proof that no other
negative-mass source estimate can hold.

## 8. Acceptance scope and remaining questions

The proved result is the full original-source, gauge-L1 integrability bound
(17) at **fixed direct physical forest resolution**, uniformly throughout
`0<=m<=1/2592`. It includes every source degree, all original and induced source contacts,
arbitrary bounded spacetime gauge spectators, colored direct-forest output rows,
bounded output curvature matrices at fixed resolution, rough compact gauge
fields and exact source saturation. It applies to the actual unconditioned
Wilson gauge law; no smooth-field or source-free replacement is made.

The following further uses require their own proofs:

- The interacting Wilson critical bare trajectory is unproved and may lie
  at negative mass. Equation (26) identifies the exact missing absolute
  probe-ratio estimate there. No compatibility with that trajectory is
  inferred from the nonnegative-mass theorem.
- The actual iterated `Q_b` path needs its own gauge-weighted source bound,
  a controlled nonlocal probe, or a proved source comparison with (19).
  [The hierarchical majorant obstruction](hierarchical_majorant_obstruction.md)
  now rules out a pointwise spatial-slice-local majorant with uniform trace
  budget on the entire compact domain: its necessary budget grows at least
  as `16/(81 a^2 R)`. Exact transport of the original spectator (19) does not
  supply a theorem for the retained hierarchical coarse fermion.
- An arbitrary fine-curvature composite row, or an arbitrary jointly
  spacetime-dependent row on a growing number of independent fine positions,
  need not admit a majorant with the fixed physical trace budget (14).
  Fine composite renormalization, as well as any source norm that actually
  requires those rows before renormalization, remains to be controlled.

The supremum of normalized conditional ratios at individual retained gauge
fields is also not asserted; (17) controls their gauge-L1 measure after
integration over retained gauge links. The conditional interaction estimates
belong to the complete blocking-step analysis.

**Review request:** compare these exact scope conditions with the full C14
acceptance and the intended mass trajectory before assigning completion.
No change of milestone criteria or automatic credit is proposed by this note.
