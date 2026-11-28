# Complete Haar-divergence certificates for the original integrated Ward condition

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/integrated_tuning`. Task `cliff40-15`, Issue 149, Wilson–Majorana
B08.3. Current task input: `e06af0b4708af246e463acf8083d2d8bc79492e5`.
The original current and Ward-condition definitions are byte-pinned in
`source_registry.json` at their separately identified immutable source.

**Status: an exact alternative certificate theorem and a verified,
sign-changing full-gauge-variable example. No certificate for the actual
Ward numerator or residual is constructed here. No B08.3 leaf or score
increment is claimed.**

The useful change is to allow exact gauge integration by parts before
asking a polynomial to be positive. Negative open sets of the original
two-history kernel do not prevent the resulting certificates. Every
original field and source remains in the original Berezin polynomial;
there is no division by a fieldwise Pfaffian, and no physical kernel
stratum is removed. The method applies also to the four independent
histories required to certify the original squared mass residual.

This is an application of the established generator/auxiliary-function
method for stationary expectations, not a claim to invent that method.
See Fantuzzi–Goluskin–Huang–Chernyshenko, [arXiv:1512.05599v2](https://arxiv.org/abs/1512.05599v2),
and Kuntz–Ottobre–Stan–Barahona, [arXiv:1606.01153](https://arxiv.org/abs/1606.01153).
The original Wilson source application, independent-history bookkeeping,
finite-regulator completeness and exact gauge fixture are given below.

## 1. The exact original polynomials before gauge integration

Keep the original `S_W`, `D_W`, `C`, the full canonical Majorana measure,
all four output spinor positions, the original clovers and the original
antiperiodic temporal signs. The original ordinary link derivative is
`X_(e,a)`, with `T_a=-i sigma_a/2` and
`U_e -> exp(t T_a) U_e`. The original coupling is `beta=4/g^2`.

For this proof only, write `A(U)=S_W(U)/4`. This explicit gauge action is

\[
A(U)=\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right),
\qquad 0\le A(U)\le12N^4.
\tag{1}
\]

The expressions `widehat s_i(U)`, `widehat tau_i(U)` and
`widehat c_i(U)` in this note mean the original **complete Berezin
coefficients before their gauge integral**. For example,

\[
\widehat s_i(U)=\ell_i\!\left(
\int d_C\lambda\,e^{-\lambda^TCD_W(m;U)\lambda/2}
(\partial_0^cS_0)_t\,\chi(0)^T\right).
\tag{2}
\]

The two other definitions replace the sink by
`partial_0^c T_0` and `chi`, respectively, and use the same complete
matrix ordering and original `ell_i`. Their gauge integrals are the
original hatted amplitudes of the original-condition source. The argument
`U` distinguishes (2) from those integrated amplitudes; no integrated
quantity is assigned a new value.

Define the original independent-history kernels, with their order fixed,
by

\[
\begin{aligned}
K_P(U,V)&=\widehat s_2(U)\widehat\tau_1(V)
                  -\widehat s_1(U)\widehat\tau_2(V),\\
K_\delta(U,V)&=\widehat c_1(U)\widehat\tau_2(V)
                  -\widehat c_2(U)\widehat\tau_1(V).
\end{aligned}
\tag{3}
\]

Every Berezin integral in (2) is a polynomial, including at every
Majorana zero. Therefore

\[
\begin{aligned}
P&=\int dU\,dV\,e^{-\beta[A(U)+A(V)]}K_P(U,V),\\
\widehat\delta&=\int dU\,dV\,e^{-\beta[A(U)+A(V)]}K_\delta(U,V).
\end{aligned}
\tag{4}
\]

These are products of separately integrated amplitudes. They are not
expectations of a product on one common history. All original
Pfaffians/minors belong to the kernels in (3); the positive exponential
in (4) is only the original gauge Boltzmann factor. No positive
fermionic spacetime measure is assumed.

For a positive target `eta`, the exact original strict residual condition
is

\[
\widehat\delta\ne0,\qquad N|\mathfrak m|<\eta
\quad\Longleftrightarrow\quad
(\eta/N)^2\widehat\delta^{\,2}-P^2>0.
\tag{5}
\]

The polynomial to which the same method must then be applied has **four**
independent histories:

\[
\begin{aligned}
&\int\prod_{j=1}^4dU_j\,
 e^{-\beta\sum_{j=1}^4 A(U_j)}
\Big[(\eta/N)^2K_\delta(U_1,U_2)K_\delta(U_3,U_4)\\
&\hspace{49mm}-K_P(U_1,U_2)K_P(U_3,U_4)\Big]
=(\eta/N)^2\widehat\delta^{\,2}-P^2.
\end{aligned}
\tag{6}
\]

Equation (6) retains every independent Majorana and gauge integral.
Replacing its kernel by a pointwise squared two-history kernel would
give a different answer and is not permitted.

If a chosen Clifford frame leaves complex coefficients in (3), the
certificate below applies to the real part of the complete polynomial.
The original reality theorem makes its integral exactly `P` or
`widehat delta`. Real and imaginary coefficient polynomials are retained
in the algebra; no spinor source or gauge field is discarded. The
imaginary integral must retain its original zero-by-reality justification.

## 2. Full weighted Haar derivatives and soundness

Allow either two histories, for (4), or four histories, for (6). Denote
their number by `r`, their full gauge configuration by
`(U_1,...,U_r)`, and put

\[
A_r=\sum_{j=1}^rA(U_j),\qquad
0\le A_r\le12rN^4.
\tag{7}
\]

The product has precisely `4rN^4` original SU(2) links. A derivative
`X_(j,e,a)` differentiates one original link in one specified history;
the sums below include all histories, all links and all three Lie
algebra directions. Define the following differential expression on a
real smooth function `H` of all these links:

\[
\mathcal L_{\beta,r}H
=\sum_{j,e,a}\left[
X_{(j,e,a)}^2H
-\beta(X_{(j,e,a)}A_r)(X_{(j,e,a)}H)\right].
\tag{8}
\]

Compact Haar integration has no boundary. Its invariant derivatives are
skew adjoint. The product rule gives, term by term,

\[
X_{(j,e,a)}\!\left(e^{-\beta A_r}X_{(j,e,a)}H\right)
=e^{-\beta A_r}\left[
X_{(j,e,a)}^2H-
\beta(X_{(j,e,a)}A_r)(X_{(j,e,a)}H)\right],
\]

and hence the exact identity

\[
\boxed{\int\prod_jdU_j\,e^{-\beta A_r}
                         \mathcal L_{\beta,r}H=0.}
\tag{9}
\]

Let `F` be the full real polynomial whose integral is being certified:
`K_P`, `-K_P`, `K_delta`, or the bracket in (6). If a polynomial `H`
and an explicit positive number `epsilon` satisfy

\[
\boxed{F+\mathcal L_{\beta,r}H\ge\epsilon
\quad\text{at every original full gauge configuration},}
\tag{10}
\]

then (9), with the normalized product Haar measure, proves

\[
\boxed{\int\prod_jdU_j\,e^{-\beta A_r}F
\ge\epsilon\int\prod_jdU_j\,e^{-\beta A_r}
\ge\epsilon e^{-12r\beta N^4}>0.}
\tag{11}
\]

No fieldwise Pfaffian enters the denominator. The last lower bound is
deliberately a crude finite-regulator bound; it is not a claimed
physical current scale. For (6), positivity alone already gives the
original admissibility and strict residual (5). The physical signed
partition `Z_N` has not been replaced by the gauge integral in (11).
The latter is merely a positive comparison factor for this inequality.

The more general correction

\[
\sum_{j,e,a}\left[
X_{(j,e,a)}H_{j,e,a}
-\beta(X_{(j,e,a)}A_r)H_{j,e,a}\right]
\tag{12}
\]

has the same zero integral, with independent polynomial vector
coefficients. Formula (8) is its sufficient gradient subclass,
`H_(j,e,a)=X_(j,e,a)H`. That subclass already gives the completeness
theorem below.

## 3. Completeness at every fixed finite regulator

**Theorem.** Fix every original finite-regulator parameter and all
original source definitions. For the full real polynomial `F` above,

\[
\boxed{
\int\prod_jdU_j\,e^{-\beta A_r}F>0
\quad\Longleftrightarrow\quad
\text{there exist a rational polynomial }H\text{ and a rational }
\epsilon>0\text{ satisfying (10).}}
\tag{13}
\]

Here a rational polynomial means a polynomial with rational real
coefficients in the real and imaginary entries of every original link,
restricted to the original compact group. Its degree is finite but is
not given a regulator-independent bound. The polynomial does not
replace the physical action or any source coefficient.

**Proof.** Only necessity needs work. Normalize the positive gauge
weight in (9) to total mass one, for this proof of a differential
equation, and write its expectation as `E_beta`. Assume
`E_beta F=c>0`. The complete product group is compact and connected.
For any real smooth `H`, integration by parts gives

\[
-\mathbb E_\beta[H\mathcal L_{\beta,r}H]
=\mathbb E_\beta\sum_{j,e,a}|X_{(j,e,a)}H|^2.
\tag{14}
\]

The product Haar Poincare constant with `T_a=-i sigma_a/2` is `4/3`:
on each SU(2), the first nonconstant Casimir is `3/4`; tensorization
preserves this constant. The ratio of the maximum and minimum normalized
densities is at most `exp(12r beta N^4)`. Choosing the ordinary Haar
mean as a comparison constant therefore gives the full weighted bound

\[
\mathbb E_\beta|H-\mathbb E_\beta H|^2
\le\frac43e^{12r\beta N^4}
\mathbb E_\beta\sum_{j,e,a}|X_{(j,e,a)}H|^2.
\tag{15}
\]

Thus the Dirichlet form in (14) is coercive on the weighted mean-zero
Sobolev space. Applying the Hilbert-space representation theorem to
the bounded functional `v -> E_beta[(F-c)v]` gives a weak solution of

\[
\mathcal L_{\beta,r}H=c-F,\qquad\mathbb E_\beta H=0.
\tag{16}
\]

For completeness, the defining weak equation is

\[
\mathbb E_\beta\sum_{j,e,a}(XH)(Xv)
=\mathbb E_\beta[(F-c)v]
\]

for every mean-zero test `v`. Equation (15) proves both boundedness and
coercivity; constants cause no compatibility problem because
`E_beta(F-c)=0`. The vector fields in (8) span the tangent space at
every point, so (8) is elliptic with smooth coefficients. Local elliptic
regularity on the compact manifold upgrades this weak solution to a
smooth one. This uses the usual compact elliptic solvability theorem;
it is not a gauge-field dynamical assumption. A primary exposition is
Richard Melrose's [MIT graduate analysis notes, chapter 4](https://math.mit.edu/~rbm/18.156-S08/Lecture-Notes.pdf).

Real polynomials in the link coordinates approximate every smooth
function on this compact product of three-spheres, together with its
derivatives through order two. One direct construction is to extend
the function smoothly to a neighborhood of the embedded product,
multiply by a compactly supported smooth function, and use ordinary
multivariable polynomial approximation with derivatives on a containing
box. Rational perturbation of the finitely many coefficients preserves
any strict derivative error. Consequently a rational polynomial can be
chosen with

\[
\|\mathcal L_{\beta,r}(H_{\rm polynomial}-H)\|_\infty<c/2.
\tag{17}
\]

The smooth coefficients and the finite sum in (8) make the implication
from the second-derivative error to (17) immediate and finite. Combining
(16)–(17) gives `F+L H_polynomial>c/2` everywhere. Choose a positive
rational `epsilon<c/2`. This proves (10). The converse is (11).

The same argument also gives the exact variational identities

\[
\boxed{
\mathbb E_\beta F
=\sup_{H\ {m rational\ polynomial}}
 \min_{U_1,\ldots,U_r}[F+\mathcal L_{\beta,r}H]
=\inf_{H\ {m rational\ polynomial}}
 \max_{U_1,\ldots,U_r}[F+\mathcal L_{\beta,r}H].}
\tag{18}
\]

Every minimum is no larger than the unchanged average by (9).
Approximating (16) to arbitrary accuracy proves the reverse supremum
inequality. The upper version follows by applying the lower one to
`-F`. This does not assume a positive spectral gap for the physical
Wilson transfer operator. The explicit gap in (15) belongs to an
auxiliary elliptic equation on the compact link integration domain.

## 4. Finite algebra and a certified search

For checking a candidate certificate, parameterize each original
SU(2) link by the complete four real quaternion coordinates

\[
U_e=x_{e,0}I+2\sum_{a=1}^3x_{e,a}T_a,
\qquad\sum_{a=0}^3x_{e,a}^2=1.
\tag{19}
\]

This is a global coordinate representation of the full group with its
exact sphere relation, not a restriction of link configurations. All
spinor indices and complete Berezin coefficients remain as in (2).
The original left multiplication derivative is the polynomial tangent
vector field

\[
X_{e,a}x_{e,0}=-\frac{x_{e,a}}2,
\qquad
X_{e,a}x_{e,b}
=\frac12\left(\delta_{ab}x_{e,0}
-\sum_{c=1}^3\varepsilon_{abc}x_{e,c}\right).
\tag{20}
\]

Equation (20) preserves the sphere relation exactly. Thus (8) sends
polynomials to polynomials. Since each plaquette has degree four,

\[
\deg\mathcal L_{\beta,r}H\le\deg H+4.
\tag{21}
\]

There are `12N^4` original Majorana coordinates. A complete two-gluino
minor has `6N^4-1` Wilson-matrix factors, each of gauge degree at most
two. Its two complete clover rows have total degree at most eight.
Consequently

\[
\deg\widehat c_i(U),\deg\widehat s_i(U),
\deg\widehat\tau_i(U)\le12N^4+6,
\tag{22}
\]

\[
\deg K_P,\deg K_\delta\le24N^4+12,
\qquad
\deg\text{[the bracket in (6)]}\le48N^4+24.
\tag{23}
\]

These are upper bounds; no uncomputed cancellation is used. Degree
means total gauge-coordinate degree at fixed original mass. Every
coefficient can be obtained by the existing complete Berezin polynomial
construction, without a Majorana inverse.

For rational inputs, (10) is a first-order statement over the real
numbers with rational polynomial data and the exact sphere equations
(19). Exact real algebraic decision is therefore one finite check for
each proposed `(H,epsilon)`. A polynomial identity expressing the left
side minus `epsilon` as a sum of squares plus multiples of the sphere
equations is a convenient sufficient certificate. No claim that every
positive polynomial is a sum of squares without such constraints is
needed for (13). The completeness statement uses exact decision of
strict positivity, not an unproved fixed-degree semidefinite relaxation.

If the physical coupling is the exact computable number
`beta_N=4 log N/K_0`, keep that value. Enumerate rational enclosing
intervals whose widths tend to zero, and check (10) uniformly for beta
in each interval. A true strict certificate at the target beta survives
on some such interval by compactness and continuity. The finite-rational
input intervals do not change the physical coupling. The same applies
to any specified computable bare mass and to the exact coefficients of
the complete real polynomial. Rational masses suffice when searching
for a strict residual witness because that condition is open in mass.

Enumerating rational polynomials, rational positive margins and input
enclosures, and deciding each associated compact polynomial inequality,
therefore gives a sound search that halts **if and only if** the target
strict integrated sign is true. For (6), it halts exactly when that
specified original strict residual has a witness at the specified mass.
Adding the existing dense rational mass search makes it complete for
the supplied finite-regulator strict residual existence question.

This is not a claim of useful asymptotic complexity or of actual
termination at every required cutoff. The proof of (13) contains the
unknown positive mean and does not supply a physical sign by itself.
In particular no bound for the needed polynomial degree is proved.

## 5. Exact sign-changing example on every full original gauge variable

The following polynomial is **an auxiliary insertion**, not the Ward
numerator and not a replacement gluino theory. It demonstrates that a
negative open set cannot by itself exclude (10), using the exact original
two-history gauge action and every original link integration.

Set `r=2` and choose the exact polynomial `H=A(U)+A(V)`. For `N>=3`,
each original plaquette contains four distinct links. On any one of its
links, its fundamental trace has Casimir `3/4`. Consequently

\[
\sum_{j,e,a}X_{(j,e,a)}^2[A(U)+A(V)]
=3\left[12N^4-A(U)-A(V)\right].
\tag{24}
\]

The complete auxiliary polynomial is

\[
\begin{aligned}
F(U,V)={}&1-36N^4+3[A(U)+A(V)]\\
&+\beta\sum_{j,e,a}
 |X_{(j,e,a)}[A(U)+A(V)]|^2.
\end{aligned}
\tag{25}
\]

Multiplying (8) out, with no deleted variable or plaquette, proves

\[
\boxed{F+\mathcal L_{\beta,2}[A(U)+A(V)]=1,}
\tag{26}
\]

\[
\boxed{
\int dU\,dV\,e^{-\beta[A(U)+A(V)]}F
=\left(\int dU\,e^{-\beta A(U)}\right)^2>0.}
\tag{27}
\]

At the identity field in both histories, all plaquette derivatives
vanish, so

\[
F(I,I)=1-36N^4<0.
\tag{28}
\]

For every even `N`, the original periodic central link field

\[
U_{x,\mu}=(-1)^{\sum_{\nu<\mu}x_\nu}I
\tag{29}
\]

has every plaquette equal to `-I`. All first derivatives again vanish,
and `A(U)=12N^4`. Using it in both histories gives

\[
F(U,U)=1+36N^4>0.
\tag{30}
\]

In particular the sign change holds at the actual physical period
`N=36`; continuity gives nonempty full-link open sets of each sign.
Equations (26)–(27) still certify its positive integral at every positive
beta. This example keeps all `8N^4` original link variables. Its special
field evaluations prove sign change only; they do not replace the full
integral in (27).

The accompanying verifier independently checks (20), the first and
second variations of every original plaquette on complete nontrivial
period-three quaternion fields, the full gauge invariance of the action
and force-square sum, the two independent histories, and the exact
Casimir coefficient in (24). It also checks a separate complete two-link
weighted-Haar fixture coefficient by coefficient through Taylor order
24, using all four quaternion coordinates and their exact Haar moments.
These are finite checks of the algebra, not numerical evaluation of
the `N=36` physical Majorana integral.

## 6. Actual next computation and the unchanged gap

At a proposed physical mass and the original fixed running coupling,
construct the full `K_P` and `K_delta` from (2)–(3). Search first for
sparse polynomial corrections with the original lattice symmetries;
accept only a complete all-configuration inequality (10). The correction
may differentiate every source coefficient implicitly through the
polynomial `H`; no source-free Pfaffian approximation is substituted.
If a useful sparse correction is found, an exact final certificate can
be checked independently of the method used to find it.

For direct B08.3 tuning, the target is specifically the four-history
polynomial (6). A successful finite certificate would give an actual
mass with `delta_N != 0` and `N |mathfrak m_N| < eta`. To complete the
unchanged gate one still needs such masses for the full required
cutoff/coupling family and the original limiting quantifiers. No such
sequence, physical sign certificate or `N=36` full-source evaluation is
provided here. The canonical score remains `2021/50=40.42`.

The actual gain is a complete route that can use cancellations under
the physical gauge integral; it is compatible with the previously proved
negative smooth-kernel open sets. The Poisson existence theorem is an
equivalence for finite-regulator certification, not the missing physical
tuning theorem.
