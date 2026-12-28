# Two endpoint bounds for the conditional gauge covariance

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

Use November §§7.1, 7.3, Theorems 8.1 and 9.1,
Lemma 9.2, (9.17)–(9.24), (9.26)–(9.35), §9.6.5 and the
linear response (8.15). Keep the normalized noise, gauge metric
and predictor of Stationary history.

* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Kernels §§1–2](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Transport §1](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.


## 1. Norms and claim

Use the cover with the histories allowed in Stationary history.
Take one step of index $J$, ratio $L$ and $\mu=1/L$ in
the notation of November §9. Work at arbitrary real cell
momentum, allowing a smaller complex cell strip when stated.
Use *physical counting per cell* as in (9.17), including
the factor $L^4$ in squared alias norms. Constants $C_J$
are fixed before $L$ and can use the neighboring orders.
Use the centered joint tangent $(a,\chi)$ of (9.6).
Here $a$ denotes fine bonds and $\chi$ the coarse frame.
Call the following bounds regular and dual bounds respectively,
allowing a common multiplier in the table.
$$
\begin{array}{c|ccc}
 &\text{fine supremum}&\text{fine first differences}&
                        \text{frame supremum}\\ \hline
\text{regular}&\mu&\mu^2&1\\
\text{dual}&\mu^3&\text{unused}&1 .
\end{array}                                                       \tag{1}
$$
The differences use the full Bloch phases. With $M$ the
weight of (9.17), regular vectors have bounded $M$ norm.
Dual vectors have bounded $M^{-1}$ norm since
$L^2\mu^3=\mu$ and $M_v^{-1/2}$ has norm at most $1/\mu$
on fine bonds. The same implications hold on the strip using
the weights at the real momentum.

Use the completed joint Hessian of (9.26) with the bond
gradient term omitted, and the fine auxiliary Hessian of
(9.28) extended by the frame identity. Denote them here by
$\overline Q$ and $Q_{\rm aux}\oplus1$. Take $j_{\rm tail}=8$
in (9.9). This is a choice of gauge completion only.
For a unit smooth external wave take the linear stationary
direction $(A_0 B,0)$, with $B$ a coarse bond wave of
unit amplitude. A dot in the following statements is a
derivative along one such background, including the coarse
field in the bond penalty. The assertions use the inverses
at zero and their first variations only.

**Proposition.** The two inverses take dual bounds to
regular bounds with multiplier $C_J$. Their difference and
its dotted version are finite sums of products of two
endpoint maps, one transposed, through counting spaces.
Each map takes counting norm one to the regular bounds
with multiplier $C_J$. The number of products is bounded
independently of $L$. Thus on the fine endpoints $x,z$
one has for either difference
$$
 \left|\nabla_x^k\nabla_z^l
       \left[\overline Q^{-1}-(Q_{\rm aux}^{-1}\oplus1)\right](x,z)
 \right|\le C_J\mu^{2+k+l},\qquad k,l\in\{0,1\},                   \tag{2}
$$
where the powers indicate zero or one lattice difference
in any fixed direction. The estimate holds after one
external momentum derivative in cell units, with the
origin within $C_J L$ of both positions. It applies in
particular to the true conditional comparison in the
constant-curl test. No assertion (2) is needed for the
individual covariances.

## 2. Fine inverse and the regulator

Use fine momenta $k$ in the centered zone. On the innermost
ball of radius $2\mu$ put $r=\mu$. Outside, use dyadic
annuli of radius $r\ge\mu$. At the flat point the symbol
of $Q_{\rm aux}^{-1}$ on such a band, with $b$ momentum
derivatives, has bound $C_{J,b}r^{-2-b}$. Indeed the
uncompleted curvature precision has two zeros at zero,
bounded derivatives of all fixed orders by Theorem 8.1
and real lower bound on transverse directions. For
$G_0=\Delta+\mu^2$ the corresponding inverse bound follows
from the scalar sine formula. In (9.28) each
$T_0=\mu^2G_0^{-1}$ thus has bound
$C_b(\mu/r)^2 r^{-b}$, and $R_0$ has bound
$C_b r^{1-b}$. The differentiated matrix inverse rule
and (9.29) prove the assertion. On a strip of width
$c_J\mu$ in fine momenta use the same estimates by
decreasing $c_J$ in the relative perturbation bound.

A smooth subdivision with derivatives $C_b r^{-b}$
and six summations by parts in the Fourier integral give
for each localized inverse with $k=0,1$ output differences
the point bound
$$
   C_J r^{2+k}(1+r|x|)^{-6}.
$$
Indeed the undifferentiated integral uses volume $C r^4$,
and on $r|x|\ge1$ differentiate six times on a longest
axis. One may first shift the **symbol** by the small
imaginary momentum and then subdivide the real cube.
Folding the position sums to a cell gives absolute row
bounds $C_J\mu^{-2+k}$ by summing $r^{-2+k}$ over bands.
This proves the first mapping assertion for the fine
inverse. With $T_0$ in place of the inverse the bounds
are $C$ and $C\mu$. The same bounds hold for each fixed
positive power of $T_0$.

For $b\ge2$, $T_0^b$ takes counting norm one to supremum
$C_b\mu^2$ with first differences bounded by $C_b\mu^3$.
In fact the squared norm of the evaluation in a specified
cell residue is bounded by
$$
 C_b L^{-4}
 \sum_{\substack{l\in(\mathbb Z/L)^4\\\mathrm{aliases}}}
  \mu^{2k}(1+|l|)^{2k-4b},\qquad k=0,1.
$$
Here use (9.17) and centered representatives, translating
the alias labels on overlaps. The sum without $\mu^{2k}$
is uniformly bounded in four dimensions for both choices of
$k$. The estimates pass to routed complex momenta as above.

To differentiate these smoothing estimates use
$\dot T=-\mu^{-2}T_0\dot G T_0$. For the site field $u$,
$$
 \|\dot G u\|_\infty\le C_J
  \left(\mu\|\nabla u\|_\infty+\mu^2\|u\|_\infty\right).
                                                                    \tag{3}
$$
This follows by expanding the two neighbors of the adjoint
link Laplacian. Each linear adjoint coefficient is of size
$C_J\mu$ and the forward and backward constant parts subtract,
leaving a first difference of the background of size $C_J\mu^2$
by Theorem 8.1. In counting norm use the same estimate with
the two norms replaced by the counting norms, so that
$\|\dot T\|_{2\to2}\le C_J$. In a differentiated fourth
power, if two undifferentiated factors stand to the right
of $\dot T$, use their evaluation estimate, then (3) and
the absolute row bounds. Otherwise two stand to its left
and one uses the counting estimate first. This also works
for powers larger than four, and for any fixed positive
power on regular inputs by (3). All estimates permit the
external momentum in the same small cell strip.


## 3. Resolvent difference

Use the linear maps of (9.6)–(9.9). For the fine-link part
of the gauge square take
$$
 L_f=\sum_{\substack{0\le i\le8\\\mathrm{regulator\ powers}}}
                  T_U^i R_U^* P_{\rm fine},
 \qquad \mathcal L=L_f+\mu^2 T_U^8 X
$$
where $\mathcal L$ is the gauge-completion map of (9.9).
The difference of the two precisions is a sum of products
$B^* C$ with $B,C$ from
$$
 \pi Z_1,\quad Z_1,\quad P_{\rm frame},\quad
 T_U^4 L_f,\quad T_U^4\mu^2 X,\quad T_U^{12}\mu^2 X,\quad
 \mu(T_U\otimes1_4)^4 P_{\rm fine}.                                \tag{4}
$$
Here $\pi$ is the block diagonal matrix of bond penalty
Hessians in November (9.26), and the frame projection takes
the coarse frame component.
Indeed the two mixed products in the square split $8=4+4$,
the frame square splits $16=4+12$, and the mass term has
a minus sign. Use real counting adjoints and their analytic
continuations. The list is unchanged after allowing one
derivative on either factor.

Every factor maps the $M$ norm to bounded counting norm.
This is (9.31)–(9.33) and the factor bounds in their proof.
Each adjoint also sends counting norm one to the **dual**
bounds (1). For $Z_1$ one needs the column sum refinement
of (9.11). A fixed fine edge belongs to at most $C_J L$
straight connectors in the patch of one bond. Each has
weight at most $L^{-4}$. For a frame derivative sum that
same weight against the absolute column bound $C_J L$
of Lemma 9.2. The final gradient of the weighted bond
mean has bounded inverse in its output variables by
the construction there. Thus the bound at a fine edge
is $C_J L^{-3}$. This argument on the complex ball
of that lemma permits the additional smooth derivative
by Cauchy. The coarse frames have bounded coefficients.
For $X^*$ use the unweighted column bound $C_J L$ on
fine bonds, $C_J L^4$ on each frame by (9.7), (9.10) and
the replication in the proof of (9.16). With $\mu^2$
and the supremum $C_J\mu^2$ from §2 this gives precisely
the two dual bounds. For $L_f^*$ the final gradient of a
smoothed field has supremum $C_J\mu^3$, also after the
derivative, since $\dot R$ costs $C_J\mu$. The last term
of (4) uses just the undifferentiated or differentiated
smoothing estimate of §2. All the patch counts apply on
routed fibers, where the cell phase over a patch costs
a fixed factor.

For dual input the solution for $\overline Q$ has bounded
$M$ norm by (9.20) and its strip estimate. Subtract all
the products $B^* C$ of (4) applied to this solution from
the right side. The resulting input still obeys dual bounds.
Apply $Q_{\rm aux}^{-1}\oplus1$ to get the regular bounds
for the solution. For the differentiated equations the
new source is the negative differentiated precision applied
to the undifferentiated solution. The differentiated
products already have the required mapping property.
For the fine auxiliary precision the local Hessian term
has bound $C_J\mu^3$ because the cubic potential tensor vanishes
on simultaneous constants at zero momentum, so a translated
product of two regular arguments uses a difference on at
least one of them. To see the zero, a constant input has
curvature starting in degree two. Polarize its degree-three
action, including the left-coordinate correction in (9.32).
The coordinate correction is a quadratic precision acting
on a product or on a constant and gives the same zero.
Finite first moments follow from (9.2) and Theorem 8.1.
For the gauge terms use (3), the derivative of $R_U$ and
the difference estimates in §2. In detail $R_0^*$ takes a
regular input to size $C_J\mu^2$, as does $\dot R^*$.
A final $R_0$ after a positive power of $T_0$ gains $\mu$.
Without an intervening power, $R_0\dot R^*$ takes the
difference of the background times the regular input
or the background times a difference of that input.
For $R_0\dot T$ use (3) after the right factor $T_0$.
The mass term uses its explicit $\mu^2$. This proves the
dual bounds and hence regularity after differentiation.

Finally apply
$$
 \overline Q^{-1}-(Q_{\rm aux}^{-1}\oplus1)
 =-\sum_{\substack{B,C\\\mathrm{products\ of}\ (4)}}
       \overline Q^{-1}B^* C(Q_{\rm aux}^{-1}\oplus1)
$$
with the signs of (4) included in $C$. The endpoint
evaluations and their differences have the indicated
counting dual norms. Cauchy–Schwarz and integration over
the unit cell zone prove (2). Analyticity in a common
strip gives the momentum derivative by Cauchy, including
the bounded cell phases. At fixed $L$, the first external
variation of the omitted term is $J_{Z,1} Z_{b,2}$,
with $J_{Z,1}=-K'$ in November §9.6.5. It vanishes
through the first external momentum jet. Thus (2) at
that jet uses exactly the physical completion of (9.26).


## 4. Nonlinear stationary coefficients

**Consequence.** With one to three unit external waves
the first three Taylor kernels of the stationary fine links
and joint frames have regular bounds in a centered
representative. Their position kernels, summed at a fixed
fine position or frame with a small exponential of the
external distances in coarse units, have the same bounds.

Use linear representative $(A_0 B,0)$ from (8.15),
(9.6) and the stationary equations. It has (1) by Theorem
8.1. For the higher terms of the fine logarithms and
centered frames impose zero flat gauge completion (9.9).
This gauge choice is possible since the tangent along each
fine gauge orbit there is $G_0$, invertible at every
momentum. Equivalently solve on the slice near identity
and transform to this linear condition by the implicit
function theorem at each fixed $L$. At orders two and
three one therefore solves (9.20) with right side the
already known lower-order forces.

For the bond penalty its differentiated gradient has the
dual bounds of §3, with any of the previously bounded
arguments, by the same analytic ball of Lemma 9.2. The
local force quadratic term on two regular arguments has
the $C_J\mu^3$ bound proved in §3, with no linear wave
requirement on either input. The cubic term uses three
fine suprema and bounded absolute sums from (9.2).
The dual bounds on the right side thus give the result
successively at both higher orders. The equations and
estimates extend to the small complex strip with each
partial sum of the at most three momenta in the strip
of §3. Shifting each Fourier contour separately gives
the asserted exponential sums with a smaller rate.
For differences the full wave phases are differentiated
before taking these sums.

For a rooted coarse endpoint keep the factor
$\Phi_y=\widehat\Phi_y c_y(U)$ of November §9.2.
Its derivatives along these regular arguments are
bounded by $C_J$ by Lemma 9.2 applied also to the
centered frame at the root. The differential in a
single arbitrary fine field has absolute row sum
$C_J L$ including after one such smooth derivative.
The same conclusions apply to any of the coordinate
paths of Kernels §1 by the length bound $2(J-1)(L-1)$.
These statements concern the tree Taylor coefficients.
The second derivative in two **fluctuations** on the
same long path need not have a bounded expectation.
It must be retained in the two comparisons until their
difference is taken.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
