# Transport of the clover and the pole on the same stationary background

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **f9433a47e12cd92df7b35e210f1693d0f94c918f**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Covariance §§1–4](overlap_deletion_covariance_dec28.md)
  **89b056b1ff0df60f4d5663dd315b5c505665f604**.
* [Spin history (1)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Kernels §§1–3](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Rectangular (3)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Stationary §§1–3](overlap_occupied_stationary_dec24.md)
  **be6db9289afcec35ad04616a858153b785a437dd**.
* [Pole (1)–(3)](overlap_window_pole_dec25.md)
  **4aeccfbd196154aa6a6885ee2e334b5fca5e0674**.
* [Stretch §§2–3](overlap_channel_jets_dec27.md)
  **f532d69f290cbbb67c71d1d9fc28090c45821dc8**.
* [Jets §§1–3](overlap_regulator_jets_dec27.md)
  **2e87e557dde4e78770cd8285c1c4b6620f25e8f2**.
* [Projection §1](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Moments (1)](overlap_gluino_moments_dec27.md)
  **ca5ca3d599f92fbbe5b6d59509c4f6e8c83b3940**.


## 1. The two transfers

Use the integrals and applied spin lifts of Spin history.
Here only Taylor kernels on the cover are computed. At a step
$s+1\to s$ of ratio $L$, let $S$ be the spin-blind
column from fine letters to coarse letters of Kernels §1,
with $m=J-1$ boxes, **without** the wave. Thus $S$ is
$L^{3/2}$ times an adjoint transport with probability
weights. In the joint stationary formulation include
$\Phi_y$ at every coarse endpoint $y$, as in Covariance
§4. For the centered covariance $K$ of Pole the coarse
value at fixed gauge arguments is $S K S^T$, by substitution
of the source, since the column commutes with the charge
matrix. All transposes in this identity include the sites.

The marked coefficient to be transported instead of a
single fine gluino is a covariant adjoint function with
two spin labels. Use the positive spin at the retained
letter and the dual test spin in the clover row, as in
the $f_A$ observation of Moments (1). The negative
output is obtained by reflection. With $F$ the original
clover and $D$ the half-overlap, the input to this
calculation is the coefficient of the constant test in
$$
             P_+(1-D) C^{-1}\big(\gamma(F)P_+\big)^T f .
                                                                    \tag{1}
$$
Here the matrix product with $D$ uses the full site kernel.
For $f$ use the test in its local lift with the dual slot
written as a column. The overall sign on transposing the
deletion is accounted for when returning to the ordered
word. The left $P_+$ is permissible because the retained
letter is positive and all block maps commute with spin.
No projection of the gauge configurations has been made.

Write $G$ for this marked function, with its coefficient
at a given site. Use the tree rule
$$
   G_{\rm out}=L^{1/2}S G_{\rm in}.
                                                                    \tag{2}
$$
Both transfers substitute the stationary gauge links before
Taylor expansion. The extra $L^{1/2}$ is just the factor
removed from the physical spacing at this step. Thus (2)
averages with $L^2$ times the probability weights and the
same transports. It never applies a propagator to the
deleted letter. At the microscopic end (1) is defined
even on an occupied kernel.

**Claim.** On an interval of fixed index $J$ with fixed
ratio $L=L(J)$, the Taylor kernels of (2) through degree
three have bounded absolute exponential sums with constants
and positive rates fixed **before** $L$. The same holds
through degree two for the regular matrix determined by
the centered pair
$$
                       (1-K)^{-1}.
                                                                    \tag{3}
$$
At a pole this means analytic continuation of the regular
matrix. The bounds hold from the microscopic end, including through the
prescribed changes of order. For (2)
one can start or restart at any level with the local
clover with the spin factors in (1), with or without the
factor $1-D$ at a microscopic start. The reading of (2)
on the constant curl is unchanged at every step.

## 2. The adjoint mark

A centered plaquette with fixed curl has the same linear
coefficient in (1) as without $D$, since $D(0)=0$ in
free momentum. The zero-field value of the mark is
zero by color, and covariance kills gradients in its
first derivative. In the space of matrices between
the two specified spin slots the possible linear
curl readings have multiplicity one by Projection §1.
In more detail the charge matrix identifies the dual
slot, complementary planes have the same character of
the even axis signs, and their exchange kills the
opposite half. Permuting the three partitions fixes one
common factor. There is no equivariant scalar linear
in a two-form. Consequently the normalization in the
following calculation can be read on **one** oriented
component and extended linearly to its spin combination.
The same calculation works before the linear combination,
for any input whose first jet is the corresponding
component and whose other Taylor kernels satisfy the
bounds below.

By (8.15) and the alias zeros of Theorem 8.1 the
stationary linear lift of a constant curl is constant
curl divided by $L^2$, modulo a gradient in the potential.
Indeed the principal link amplitude at zero momentum is
$1/L$ and differentiation of its plane wave contributes
$1/L$ more. Differentiating the principal amplitude
adds only a constant potential. All other aliases have
zero first jet. The constant and gradient parts are
annihilated by the mark on the cover. Thus (2) preserves
the reading, including the average over each displacement
and coordinate order.

For the first potential tensor subtract the same multiple
of the linear clover at the root. The remainder kills
affine potentials by the gradient identity and its zero
curl reading. Taylor expansion of $A_0$ about each fine
input root therefore gives, per unit of incoming norm,
a cost $C_J L^{-3}$ before the $L^2$ in (2). Use two
fine differences of $A_0$ in Theorem 8.1 and two distance
moments. The image of the subtracted stencil has bound
$C_J$ after scaling. Use an exponential of the sum of the
distances from the root with a small fixed rate. The old
distances in the new weight cost at most a fixed multiple
of their sum divided by $L$, besides the displacements
of the lifted kernels and the initial root shift of at most
$2(J-1)$ coarse units. With one half of the old rate
reserved, the moments just used are bounded. This gives
a recurrence with leading factor $C_J/L$.


At order $k=2,3$ use the based curvature representation
of Stationary §3 after subtracting the covariant completions
of all lower orders. The first unmatched degree kills a
gradient in each argument by the differentiated covariance
law. In replacing each such argument by a circulation one
may choose coordinate paths from the root and telescope
through elementary squares, at most a fixed polynomial
in the distances. Carry the inherited term directly in
these coordinates, with no repeated polynomial loss.
Each linear curl lift costs $C_J L^{-2}$ by Theorem 8.1,
so its diagonal factor is $C_J L^{2-2k}$. The new
terms after subtraction use the already bounded lower
orders. For their absolute sums use Covariance §4.
A lifted linear curvature has size $C_J L^{-2}$ at
**each** of the three Taylor orders by the difference
bound there. The nonlinear plaquette terms use at least
two potentials of size $C_J/L$. Products on the paths
in the completion cost fixed moments of the old length.
The derivatives of the new transports have bound $C_J$
because each marked potential brings $1/L$ against path
length $C_J L$. This gives a bound $C_J$ after scaling
by $L^2$, in the indicated exponential sums. A smaller
positive rate can be used for each newly generated
degree. Fix these three rates in order. The three
contractive inequalities prove the claim for (2).
At the bare end the clover is local. For the half-overlap
in (1) use the exponentially summed differentiated
chains of the [one-label bound](overlap_schedule_breaking_dec26.md),
Lemma 1, blob **0992360b2935d173f30409d694a615f25f76e188**.

## 3. An inverse with no pole on the principal alias

For the rest of this note write $B$ for (3). The name of
the external coarse gauge argument in Covariance will
not be used. In the annihilator equation $M K=N$ of
Pole (2) one has
$$
                 B=(M-N)^{-1} M,\qquad K=1-B^{-1}.
$$
At flat links $M-N=-1$ and $B=D_H^\dagger$ in the
notation of Pole. Hence (3) is regular through zero
momentum. Use the inverse of the following block matrix
in fine and coarse counting spaces,
$$
 \begin{pmatrix}
      B&S^T\\ -S&1-SS^T
 \end{pmatrix}.
                                                                    \tag{4}
$$
Its lower diagonal inverse block is $B_{\rm out}$.
Indeed the Schur complement is
$1-SS^T+S B^{-1}S^T=1-S K S^T$.
This identity first holds on the auxiliary finite spin
meshes at the flat germ. Equivalently use Rectangular
(4)–(7) in the source quotient at that germ. The
annihilators of its stationary output agree with the
transported tree pair through degree two. Only the
regular expression (4) will be used at the pole.

Scale (4) on **both sides** by
$\operatorname{diag}(\sqrt L,1)$, meaning multiplication
on the left and right by that same diagonal matrix.
This does not change its lower inverse block.
For a real cell momentum $p$ the flat fine diagonal
on the alias $q_l=(p+2\pi l)/L$ is $L D_H(q_l)^\dagger$,
where $H$ is the incoming projection. Its inverse for
$l\ne0$ has norm at most $C_J/(1+|l|)$. Indeed by
Spin history (5)–(6) and the occupied graph formula
$K_0=-\mathrm i\slashed v$ has a pole of size at most
$C_J/|q_l|$, and $B^{-1}=1-K_0$. This holds on a
smaller complex cell strip since $D_H^\dagger$ has bounded
first momentum derivative and the fine argument changes
by at most the strip width divided by $L$. Also the
two scaled off-diagonal blocks have bounded norm.
For a constant field this follows from the probability
weights, whose row sum is one and column sum is
$L^{-4}$ before the factor $L^{3/2}$. The same Schur
test applies on the strip and to each of the first two
field derivatives on the regular inputs of Covariance.
The path count cancels the potential bound on a
differentiated step. The rooted frame is included.

Eliminate all nonprincipal fine aliases. The remaining
lower diagonal block is bounded. At $p=0$ the two
off-diagonal blocks on the principal alias are $1,-1$,
and its fine diagonal block is zero. In this last
two-by-two block the inverse is bounded by the lower
diagonal bound plus two. The entries have bounded first
derivatives on a smaller strip, including the principal
one by the factor $1/L$ in the momentum argument.
This controls a ball of radius fixed before $L$.
Outside that ball eliminate also the principal alias
and use the bounded flat output $D_{H_{\rm out}}^\dagger$
as inverse Schur complement, by Spin history (2) and
Pole (2). The entire scaled inverse has a common
bound $C_J$ on a small strip, including on both
sides of alias relabelings. Thus the identities first
proved off the pole extend to that point with all
derivatives needed in (4).


## 4. The regular spinor coefficients

For the flat matrix use its analytic spin symbol from
Spin history §3, with a path from the input to the
output for a covariant completion. At degree $k=1,2$
of the incoming $B$ retain the first unmatched tensor
in based circulation coordinates, as in §2, now also
including the distance of the second endpoint. The
leading contribution of that tensor to the scaled
fine block of (4) is bounded in operator norm by
$$
                        C_J L^{1-2k}
$$
times its absolute kernel norm. This follows by the
Schur test with one factor $L$ in (4) and $k$ linear
curls as in §2. Rooting at either end is allowed
because the incoming lengths include both ends.
For the terms generated from the completed lower
degrees at least one regular potential of size $C_J/L$
enters the fine block. Each differentiated path
costs its old length with the spare exponential.
For the two scaled off-diagonal blocks and their
product use §3. At degree two the product of two
first derivatives of the scaled matrix with the
intervening flat inverse is bounded by those same
estimates. Differentiating an inverse contributes
the two exterior inverses with the sign $-1$ on
a single differentiated block.

To pass these operator bounds to absolute position
sums at the coarse output, use independent complex
momenta for the incoming spin wave and the $k$
gauge waves. The lower inverse block has fixed spin
and color size. Use the strip above on all routed
momenta. The phases on one cell patch are bounded,
and phases from an incoming path of length $r$
cost at most $\exp(C c_J r/L)$, as in §2. Thus the
bounds just obtained hold entrywise on a strip of
width independent of $L$. Fourier contour shifts
give the absolute sums with a smaller positive rate.
The subtracted lower-degree completions cost only
the preceding bounds. Here even the first unmatched
degree contracts by $C_J/L$, so conversion with
fixed polynomial losses at the coarse end may be
done directly using the strip estimate. This proves
both recurrences, taking $L$ large after the rates
and constants are chosen.

One can choose these radii and rates before the ratios
also for changes of index. At a receiving level of index
$j$, the incoming step has index $j$ or $j+1$. Use the
two pre-ratio bounds of Theorem 8.1 and Spin history,
including at the transition. First fix rates and radii
for the flat terms at every index. For each next order,
the generated terms after subtracting the lower orders
use only those preceding choices at both levels. Fix
its rate at each receiving index below both available
generated rates and take its radius at least four times
the larger bound, also including the starting value.
For the linear marked tensor use the zero-reading
remainder of §2 as the inherited term. Each diagonal
term from index $J$ uses only its own prescribed
radius and rate and those of the receiver, which is
$J$ or $J-1$. Its incoming phase cost
$\exp(C c_j r/L)$ and the fixed polynomial losses
are paid by the prescribed incoming exponential
after increasing $L(J)$. Thus the contraction constant
may depend on the prescribed rates and the two
radii. Require its contribution at the prescribed
incoming radius to be at most one quarter of the
receiving radius at both possible receivers. There
are finitely many such requirements on $L(J)$, all
independent of that ratio. The asserted uniform bounds
then propagate directly from the bare start, even
across the changes. One may restart (2) with a local
clover inside any of the plateaus.

In particular for a fine soft momentum $p$ the
regular symbol at flat links and the linear link
vertex have the following values, with the
indicated errors bounded before the ratio,
$$
 \begin{aligned}
 \|B_0(p)+\mathrm i\slashed p/2\|&\le C_J |p|^2,\\
 \|B_{1,\nu}(q,p)+\gamma_\nu\,\operatorname{ad}X/2\|
        &\le C_J(|p|+|q|).
 \end{aligned}                                                     \tag{5}
$$
The generator $X$ has unit norm in the link metric
$-\operatorname{Tr}(XY)/2$. For the second formula
differentiate the two-end gauge law at a site wave
as in [Gauge (3)](overlap_window_gauge_dec25.md),
blob **25bba83cdbfe256887b59afe61ea52c6561beb53**.
The minus sign compared with $M$ there follows from
$B=(M-N)^{-1}M$. Higher fixed momentum derivatives of
the regular jets are bounded by Cauchy. This use of
(3) has not introduced a physical propagator at
a singular gauge configuration.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
