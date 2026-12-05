# Exact positive fractional Wilson convolutions and the complete magnetic CAR commutator

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/analytic_bridge`.
Issue #150, task `cliff40-16`, existing PR #292. Instruction main:
`35deed1870084fb8284d09dd254b9b13c4f57685`.
Original magnetic source input:
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.
The published complete-density connection input is
`b0488542273b062a47e39808cd66a291639b0c0a`.

The author identified the Hartman--Watson infinite-divisibility theorem
and derived its exact Wilson-kernel application and the complete magnetic
commutator below. The root independently checked the corrected primary
theorem and the normalization, and suggested using localized link changes
and the full spatial resolvent in the supremum norm. These are authorship
contributions; a distinct mathematical review is required.

**Result.** Every positive real power of the original normalized Wilson
gauge convolution is a positive Markov integral, including its square root
and the product over all original spatial links. At `m=-1/2`, the original
contracted four-output balanced magnetic source satisfies

\[
\boxed{
\sum_a\left\|
\left[\left(K/\lambda_0^{3N^3}\right)^s,
                 \widehat{\chi^B}_a\right]\psi
\right\|^2
\le\frac{9216N^3s}{\beta}\|\psi\|^2,
\qquad s\ge0,\quad\beta\ge1.
}
\tag{1}
\]

Here `K` is the complete original product of spatial-link Wilson
convolutions, and the source is exactly the complete spatial colour--fermion
contraction from [the original source theorem][car], equations (2)--(6).
It is not the open coefficient leg of the preceding mass-frame estimates.
Every original spinor output, Fock coordinate and gauge link is retained.

## 1. Corrected primary theorem and the exact clock

The external mathematical input is Hartman's Theorem 1.0(a), including
equation (1.2), in [the 1976 primary paper][hartman], pages 267--268,
read together with [its erratum][erratum], page 725. For each `beta>0`,
Hartman's notation `W(dr,beta,infinity)` denotes a probability law on
the nonnegative real line satisfying

\[
\frac{I_\mu(\beta)}{I_0(\beta)}
 =\int_0^\infty e^{-r\mu^2}W(dr,\beta,\infty),
\qquad\mu\ge0.
\tag{2}
\]

That law is infinitely divisible. The erratum corrects the auxiliary
endpoint definitions in the proof of Theorem 1.1(a), specifies the
auxiliary function in Proposition 3.1, and deletes the remark after
Proposition 3.2. It does not withdraw or restrict the quoted assertion.
Both the original displayed formulas and the erratum were inspected as
page images; missing mathematical symbols in text extraction were not
filled by assumption.

Use Hartman's law at its positive real convolution power `s`, denoted
`W^{*s}`. Infinite divisibility means that its Laplace transform is the
`s`-th power of (2); the exponent `s` is an auxiliary representation of
the same original convolution, not a change of the regulator. At `s=0`
the law is concentrated at zero. The positive measure

\[
\left[\frac{I_0(\beta)}{I_1(\beta)}\right]^s
 e^{-r}W^{*s}(dr,\beta,\infty)
\tag{3}
\]

has total mass one by (2) at `mu=1`.

The original positive Haar Casimir is `-sum_a (L_e^a)^2`, with full
spin-`j` eigenvalue `j(j+1)`. Equations (2)--(3) imply the exact full
operator identity

\[
\boxed{
\left(K_e/\lambda_0\right)^s
 =\left[\frac{I_0(\beta)}{I_1(\beta)}\right]^s
 \int_0^\infty
 e^{-r}\exp\!\left[4r\sum_a(L_e^a)^2\right]
 W^{*s}(dr,\beta,\infty).
}
\tag{4}
\]

Indeed the complete spin-`j` eigenvalue on its right is

\[
\left[\frac{I_0(\beta)}{I_1(\beta)}\right]^s
\left[\frac{I_{\sqrt{1+4j(j+1)}}(\beta)}{I_0(\beta)}\right]^s
=\left[\frac{I_{2j+1}(\beta)}{I_1(\beta)}\right]^s
=\left(\frac{\lambda_j}{\lambda_0}\right)^s.
\tag{5}
\]

Thus the heat clock is **`4r`** in the Haar-generator convention of the
original lattice. The original scalar normalization is
`lambda_0=2 exp(-beta) I_1(beta)/beta`. No scalar vacuum factor is omitted.
All eigenvalues, with their entire multiplicities, are included in (5).
Bounded spectral functional calculus identifies the two operators on the
whole original gauge Hilbert space.

Each heat integral in (4) preserves nonnegative functions, constants and
normalized Haar measure; it is symmetric in its two gauge arguments.
The positive probability mixture therefore has all four properties.
For `s>0` it has a smooth transition density: the Bessel series gives
decay faster than every power of `j` for its eigenvalues raised to `s`.
This density conclusion is not needed for the subsequent arguments,
which also hold directly with transition probabilities.

Taking independent copies of (3), one for every original spatial link,
gives the same assertions for
`(K/lambda_0^(3N^3))^s`. Its fractional power is exactly the product of
the commuting link powers. The heat clocks and the positive kernels are
an identity for the original gauge operator. They do not assert a
positive four-dimensional Wilson Pfaffian measure.

## 2. Exact fundamental and adjoint increments

Keep an original spatial configuration `U` fixed. In this section an
expectation means integration of `V` against the complete positive
transition probability just obtained, starting at `U`; it is not an
expectation in a different gauge theory. Distinct links vary independently.
Fourier multiplication in the complete fundamental and adjoint
representations gives

\[
\begin{aligned}
\mathbb E[\,V_e\mid U\,]
 &=\left[\frac{I_2(\beta)}{I_1(\beta)}\right]^s U_e,\\
\mathbb E[\,\operatorname{Ad}V_e\mid U\,]
 &=\left[\frac{I_3(\beta)}{I_1(\beta)}\right]^s
                         \operatorname{Ad}U_e.
\end{aligned}
\tag{6}
\]

The same relations hold for inverse orientations. For each original
plaquette, the four links are distinct on the periods under consideration.
Successive integration of its ordered four factors therefore gives

\[
\begin{aligned}
\mathbb E[\,V_p\mid U\,]
 &=\left[\frac{I_2(\beta)}{I_1(\beta)}\right]^{4s}U_p,\\
\mathbb E\|V_p-U_p\|^2
 &=2\left\{1-
      \left[\frac{I_2(\beta)}{I_1(\beta)}\right]^{4s}\right\}.
\end{aligned}
\tag{7}
\]

The norm in the second line is the fundamental operator norm. Its exact
square for two special-unitary two-by-two matrices is two minus the
real trace of their relative matrix. For an arbitrary fixed real adjoint
vector, the analogous squared increment in (6) is twice its squared
norm times `1-[I_3(beta)/I_1(beta)]^s`.

The already established full Bessel-ratio inequalities give

\[
\begin{aligned}
-\log[I_2(\beta)/I_1(\beta)]&\le2/\beta,\\
-\log[I_3(\beta)/I_1(\beta)]&\le5/\beta.
\end{aligned}
\tag{8}
\]

The second line is the sum of the bounds `2/beta` and `3/beta`.
The inequality `1-exp(-u)<=u` is used below only for nonnegative `u`.

## 3. Every clover leaf and the full spatial mass frame

The original full clover coefficient is
`F_ij^a=-sum_(four leaves) tr(T_a U_p)/2`, with
`T_a=-i sigma_a/2`. For one leaf, its three-color squared change is
at most one quarter of the fundamental squared matrix change.
In quaternion coordinates the difference is exactly the omitted
scalar-coordinate square divided by four; this is an inequality for
the full physical curvature, with no coordinate omitted from the model.
The squared triangle inequality for the four original leaves and (7)
therefore give

\[
\mathbb E\sum_a|F_{ij}^a(V)-F_{ij}^a(U)|^2
\le8\left\{1-
       \left[\frac{I_2(\beta)}{I_1(\beta)}\right]^{4s}\right\}.
\tag{9}
\]

At `m=-1/2`, use the entire original matrix

\[
B_{-1/2}=\frac72 I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),
\qquad\frac12I\preceq B_{-1/2}\preceq\frac{13}{2}I.
\tag{10}
\]

For a full site--color vector the supremum norm here is the largest
Euclidean three-color norm at a site. Every covariant shift has norm one
in this norm. The convergent complete Neumann series for (10), without
discarding any of its terms, proves

\[
\|(B_{-1/2}+uI)^{-1}\|_{\infty\to\infty}
\le\frac1{1/2+u},\qquad u\ge0.
\tag{11}
\]

Each full clover coefficient vector has site supremum norm at most two.
Consequently the three full coefficient vectors
`(B_(-1/2)(U)+uI)^(-1) F_ij(U)` have that norm at most
`2/(1/2+u)` separately. These vectors include all original sites and
colors.

At each site the difference `B_(-1/2)(V)-B_(-1/2)(U)` is the sum of
six changed adjoint hops, each with coefficient `-1/2`. Apply
the six-term squared triangle inequality, then the adjoint increment
identity following (7), and sum all three planes and all sites. This
gives the exact uniform bound

\[
\begin{aligned}
&\mathbb E\sum_{i<j}
\left\|
[B_{-1/2}(V)-B_{-1/2}(U)]
[B_{-1/2}(U)+uI]^{-1}F_{ij}(U)
\right\|^2\\
&\quad\le
\frac{216N^3}{(1/2+u)^2}
\left\{1-\left[\frac{I_3(\beta)}{I_1(\beta)}\right]^s\right\}.
\end{aligned}
\tag{12}
\]

The factor 216 is `6*(1/4)*6*2*4*3`: six-term Cauchy, the squared
hop coefficient, six neighbors, the adjoint increment, the squared
clover supremum two, and three planes. No independence of different
plaquettes or cancellation of different hops is assumed in (12).

Use the full resolvent identity in the norm-convergent integral for
`B_(-1/2)^(-1/2)`. The outer resolvent has operator norm at most
`1/(1/2+u)` at every `V`. Minkowski's inequality for the transition
probability and the three-plane coefficient norm, together with (12),
uses precisely

\[
\frac1\pi\int_0^\infty
\frac{u^{-1/2}}{(1/2+u)^2}\,du=\sqrt2.
\tag{13}
\]

It follows that

\[
\begin{aligned}
&\left\{\mathbb E\sum_{i<j}
\left\|[B_{-1/2}(V)^{-1/2}-B_{-1/2}(U)^{-1/2}]
                                F_{ij}(U)\right\|^2\right\}^{1/2}\\
&\quad\le
\left\{432N^3\left[1-
           [I_3(\beta)/I_1(\beta)]^s\right]\right\}^{1/2}
\le\sqrt{2160N^3s/\beta}.
\end{aligned}
\tag{14}
\]

For the other part of the complete coefficient change, (9), the three
planes, and `||B_(-1/2)(V)^(-1/2)||<=sqrt(2)` give

\[
\begin{aligned}
&\left\{\mathbb E\sum_{i<j}
\left\|B_{-1/2}(V)^{-1/2}[F_{ij}(V)-F_{ij}(U)]
\right\|^2\right\}^{1/2}\\
&\quad\le
\left\{48N^3\left[1-
             [I_2(\beta)/I_1(\beta)]^{4s}\right]\right\}^{1/2}
\le\sqrt{384N^3s/\beta}.
\end{aligned}
\tag{15}
\]

Adding (14) and (15) proves a full coefficient-vector increment bound
with constant `sqrt(2160)+sqrt(384)`. Every spatial entry of the
nonpolynomial mass frame is still present.

## 4. The actual four-output magnetic CAR source

The exact source identity from [the original source theorem][car],
equations (2), (3) and (6), is

\[
\sum_a(\widehat{\chi^B}_a)^\dagger\widehat{\chi^B}_a
=2\sum_{i<j}F_{ij}^TB_{-1/2}^{-1}F_{ij}\,I.
\tag{16}
\]

Its proof is algebraic for any real complete site--color coefficient
vectors: the creator and annihilator spinor blocks give their complete
CAR anticommutator, and the full spin trace removes the cross-plane terms.
Therefore the same identity applies to the difference of the two real
coefficient vectors `B_(-1/2)(V)^(-1/2)F_ij(V)` and
`B_(-1/2)(U)^(-1/2)F_ij(U)`. In particular

\[
\begin{aligned}
&\sum_a
[\widehat{\chi^B}_a(V)-\widehat{\chi^B}_a(U)]^\dagger
[\widehat{\chi^B}_a(V)-\widehat{\chi^B}_a(U)]\\
&\quad=2\sum_{i<j}
\left\|B_{-1/2}(V)^{-1/2}F_{ij}(V)
      -B_{-1/2}(U)^{-1/2}F_{ij}(U)\right\|^2 I.
\end{aligned}
\tag{17}
\]

Here the identity acts on the entire original Fock space. It is not a
product rule for separately mapped coincident Grassmann sources. The
pairing remains in the exact canonical density and the original transfer.

The commutator in (1) has the kernel given by the transition probability
times the difference in (17). Cauchy--Schwarz against this probability,
followed by its symmetry and Haar invariance, bounds its squared norm by
the supremum over `U` of the expected positive operator in (17), times
`||psi||^2`. Equations (14)--(17) bound that supremum by

\[
\begin{aligned}
2(\sqrt{384}+\sqrt{2160})^2\frac{N^3s}{\beta}
&=(5088+1152\sqrt{10})\frac{N^3s}{\beta}\\
&<8832\frac{N^3s}{\beta}
<9216\frac{N^3s}{\beta}.
\end{aligned}
\tag{18}
\]

The first strict inequality uses `sqrt(10)<13/4`. At `s=0` all
commutators vanish and (1) holds directly. This proves (1) for every
original full column; no finite kinetic moment is needed for this upper
bound. The proof works equally with full Hilbert--Schmidt spectators.

## 5. The remaining physical comparison

Equation (4) settles positivity preservation for the fractional original
Wilson gauge convolution; equation (1) controls its full spatial product
against the actual contracted balanced magnetic source. Neither result
identifies the gauge convolution with the interacting transfer
`sqrt(v)L^dagger K sqrt(v)L`, nor moves the canonical polar frame through
a thermal arc. The complete density factors, electric derivative and
both original histories remain to be controlled in that comparison.

In particular a direct Jensen estimate for the norm of a whole-product
fractional convolution still contains the full moment
`sum_e <-log(K_e/lambda_0)>`, which can be extensive. The factor `N^3`
in (1) and that full moment have not been divided out of a physical
partition or current reading. A uniform original-normalized two-arc
reader gap or the negative Ward numerator does not follow from (1).
No completed gate or score increase is claimed.

## Verification

`check_full_wilson_fractional_positivity.py` checks the exact Casimir/clock
normalization, the complete finite CAR difference identity with all 64
Fock states and all four outputs, the quaternion leaf inequality, the
six-hop coefficient and all displayed constants. These are algebraic
checks. Infinite divisibility is the explicitly cited corrected primary
theorem; positivity and the full infinite-spectrum identity follow from
the probability mixture (4), not a finite spectral test.

[hartman]: https://www.numdam.org/article/ASNSP_1976_4_3_2_267_0.pdf
[erratum]: https://www.numdam.org/item/ASNSP_1976_4_3_4_725_0.pdf
[car]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
