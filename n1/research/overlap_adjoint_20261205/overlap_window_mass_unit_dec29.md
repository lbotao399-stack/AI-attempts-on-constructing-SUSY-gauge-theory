# The mass unit and the conditional tests through changes of order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use [Energy (1)–(4)](overlap_energy_units_dec29.md) with its
physical normalization, fixed selected period $d$ and full
increasing schedule. Keep the assumptions of that note, including
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16, 48, 118–120 and 122.2. In particular the one-step
bounds below use the original gauge action, smooth collar, fitted
waves, rooted integrations and common denominator.

* [Columns (2), (4)–(7)](overlap_schedule_columns_dec26.md),
  [Products (1), (3)](overlap_schedule_products_dec26.md),
  [Common §§1–2](overlap_schedule_common_dec26.md).
* [Tree §§1–4](overlap_window_tree_dec25.md),
  [Loop (1)–(4)](overlap_window_loop_dec25.md),
  [Match §§1–5](overlap_window_match_dec25.md),
  [Running §§2–4](overlap_order_running_dec26.md).
* [Spin history §§1–4](overlap_schedule_bands_dec26.md),
  [Stationary history §§1–3](overlap_schedule_stationary_dec26.md),
  [Step §§1–3](overlap_schedule_step_dec26.md),
  [Regular (1)–(2)](overlap_channel_regular_dec27.md).
* [Scalar (2), (4)](overlap_charged_scalar_dec25.md),
  [Transport §1](overlap_charged_transport_dec25.md),
  [Weights §1](overlap_deletion_product_dec28.md),
  [Square (1)–(3)](overlap_window_square_dec29.md).

## 1. Physical units

Write $r=r_3$ for the fixed reference of the signed mass pair
and $M_s$ for the weight-three matrix in Columns (4) on the two
charged coordinates, starting at $N$. On a step $s+1\to s$
write $j=J_{s+1}$, $L=L_{s+1}$. The leading matrix of $L^3 M_s$
is $(h_s/h_{s+1})^2 1$ by Columns (2). In physical signed slots
the matrix for the sum over children times $1/L$ is
$$
        \lambda_s=(h_{s+1}/h_s)^2 L^3 M_s .
$$
Indeed the weight-three columns dual to the reading must be
multiplied by $h_s^2$ to have unit raw pair reading on level
$s$. The physical constant stencils at $N$ have coefficient
$h_N^{-2}$ in a column with reading one. By Products (1), (3)
and Columns (7),
$$
\begin{aligned}
 R_N
 &=a_N^4 h_N^{-2} M_{N-1}^{-1}\cdots M_r^{-1} a_r^{-3} h_r^2\\
 &=a_N\lambda_{N-1}^{-1}\cdots\lambda_r^{-1},\\
 q_N&=\frac{a_N}{\|\lambda_r\cdots\lambda_{N-1}\|}.
                                                                    \tag{1}
\end{aligned}
$$
Here $a_s$ is the physical spacing. The signed basis changes
only a coordinate sign. Charge modulo four and the absence of
a lower field make this a two-dimensional calculation. In
particular the ramps of the slot weight leave no endpoint
power of $h_N$.

Write $u_s$ in this note for the unit-covariance test of
Square (2), distinct from an extracted vacuum scalar. We prove
$$
 \boxed{\displaystyle
  C^{-1}\le \frac{q_N}{a_N}
     \exp\left(\sum_{\substack{r\le s<N\\\mathrm{steps}}}
               \frac{u_s}{\beta_{s+1}}\right)\le C .}               \tag{2}
$$
We need the bounded multiplicative error over the **whole**
chain. A constant per plateau would not suffice.

## 2. Estimates used across a change of ratio

We specify how to apply the constant-order comparison of Running
without restarting the mass at a change of order. The flat
projections are exactly Spin history (1)–(3) even at a change.
Use its end estimates and the stationary cover rows of Stationary
history. Use six normalized derivatives and two position moments
for the comparison as in Running §2. They are available on both
sides since $J_s\ge6$. Keep the original higher norms on the
unmarked recursion. Constants $C_j,C'_j,p_s$ have the meaning
of Step §1. Delays may absorb any specified finite list in
Regular (2). In particular for each such list, any fixed
$\eta>0$ there can also be used in
$$
 C'_j(1+b_s)^{C'_j}\le S_s^\eta,\quad
 \nu_s=(\log x_s)^{-9/10},\qquad
 p_s\,\exp(-c'_j \nu_s b_s)\le x_s^{-10}.                          \tag{3}
$$
Indeed $\nu_s b_s\ge(\log x_s)^{11/10}$, and the constants,
including $1/c'_j$, obey Step (3) before these last delays.
The same holds at the smaller rate $c\nu_s$ for any fixed
positive $c$ used below. One may make the ratio of consecutive
$x_s$, of consecutive $S_s$, and of consecutive $\nu_s$
arbitrarily close to one, since $x_{s+1}-x_s$ is a constant
times $\log L$.

Use the Tree and Loop recursions themselves from the bare
end. For estimates use the weight $(1+l)^2\exp(c\nu_s l)$
at connected length $l$, with the fixed multiplier $c$ decreased
a finite number of times between successively forced equations.
This is an estimate on the same Taylor coefficients. A step
converts the old length to at most $C_j+C l/L$ plus the
displacements of its fixed number of ends and stationary
arguments. Hence the old exponential pays the inherited
exponential even after doubling its rate for a moment bound.
The end and curl sums are those of Spin history and Stationary
history (2)–(3), since $c\nu_s$ is below the prescribed
positive rates after delay. The small-rate issue in the
homogeneous estimates is as follows.

* For the flat Tree pair remove the compact matching
  representative of each constant reading. At displacement
  $l\le L$ the zero reading gives the end difference with
  factor $C_j l/L$. Divide by $(1+l)^2$. At $l>L$ use
  the undifferenced product with ratio
  $C_j(1+l/L)^2/(1+l)^2$. Thus the factor is $C_j/L$,
  independently of a lower bound on the rate. The constant
  is preserved since the signed child sum has factor
  $L^{-1}L^4(L^{-3/2})^2=1$. The endpoints on a
  nonprincipal alias vanish at zero by Spin history (2).
* For a curvature coefficient of order $k=1,2$ inherit
  its existing based curls as in Tree (3), gaining
  $C_j L^{-2k}$. The generated terms use the lower orders,
  the stationary jets and the open kernels. At each order
  their differentiated path sums, axial expansions and
  changes of base cost at most $C'_j(1+b_s)^{C'_j}$ times
  the lower bounds. For each fixed length power this
  follows by decreasing $c$ and using
  $\sup_{l\ge0} l^m e^{-c\nu_s l}\le C_{m,c}\nu_s^{-m}$.
  For changes of spin assignment use the same signed lift
  on the short term. The winding tail has length at least
  $c'_j n_s$ in the relevant step units.
* In Loop (3) the homogeneous four-slot bounds are
  $C_j L^{-2}$ unmarked and $C_j L^{-3}$ marked by
  the four ends of Loop §4. The unmarked two-slot bound is
  $C_j(L^{-1}+L q_{f,s+1})$ since the incoming kinetic
  coefficient vanishes at its own mesh frequency. The
  factor $Lq_{f,s+1}$ uses the ratio of this step, by
  Step (2). In the two-jet cancellation use the
  $L(1+l/L)^2+L+l$ estimate at $l>L$ and the second
  difference at $l\le L$ as in Running §2. The refit at
  the output frequency uses its own nonzero wave
  denominator. The marked two-slot zero has the same
  first difference as the Tree pair. The four-to-two
  and connected $W,F$ terms use the fixed-ratio
  bounds of Loop §4. In the latter term the crossing
  contraction fixes the unmarked anchor, so no free
  translate is summed. Each such forcing uses a lower
  equation and can use a smaller $c$.

Choose these homogeneous constants below $1/4$ before the
slot weights and delays. In the order just given, each
equation has bounded forcing times the stated powers of
$1+b_s$, with a further $1/x_s$ on the loop equations by
Weights §1. In particular for any prescribed small
$\eta>0$ the Tree norms are bounded by $S_s^\eta$ times
a constant, and the Loop norms, $|\zeta_s|$ and $|\alpha_s|$
by $C S_s^\eta/x_s$. To see the uniformity, split the
exponent budget $\eta$ among the finite forcing equations,
taking smaller budgets on inputs to products. For any such
budget $\eta'$ the ratio $S_{s+1}^{\eta'}/S_s^{\eta'}$
can be kept below $3/2$. Thus the weighted geometric
recursion has ratio below $1/2$ through every transition.
Here $\zeta_s$ is the calculated wave and $\alpha_s$ the
mass reading subtracted in Loop (3).

On the cover the two charged assignments can be run as two
columns. Integer charge of the tree, unmarked quadratic
graph and the terms of Loop (1)–(2) forbids a crossed
reading, and reflection exchanges the two signed entries
as in Transport §1. Thus the subtracted mass matrix in
the two physical columns is $\alpha_s 1$. Integer charge
is used here only in the Taylor recursion. The actual
integrated columns will be allowed to mix.

## 3. Comparing with the integrated columns

Use the additive representation of Match §§1–4 on these
same levels. Its input at $N$ is the raw signed pair acting
on the whole ket, with the third list on a send. In physical
slot coordinates keep the two columns at each step and put
the inverse of their two-by-two reading on the **right**.
At the step divide the pair sum by $L$ as in Tree (1).
The norm on a physical pair is the ordinary marked norm
divided by $h_s^2$. This gives the matrix version
$\widetilde\lambda_s$ of Match (7). There is no scalar
mark of charge two modulo four.

Here are the error bounds for this use of Running (3).
Let $R_s$ be the unmarked positive-degree remainder of
Match, and $G_s$ the two-column remainder after the
normalized tree and loop terms, in the indicated slot units.
These letters in the estimates refer to remainders, not
the physical $R_N$ of (1) or the open response of Square.
With $g=x_{s+1}^{-1/2}$,
$$
\begin{aligned}
 \|R_s\|+h_{s+1}^2|z_s-\zeta_s|
 &\le (C_j/L)\|R_{s+1}\|+p_s g^3,\\
 \|G_s\|+\|\widetilde\lambda_s-(1+\alpha_s)1\|
 &\le (C_j/L)\|G_{s+1}\|+p_s\|R_{s+1}\|+p_s g^3 .                   \tag{4}
\end{aligned}
$$
We detail the points relevant to the constants.

1. Use the three projected mass jets on the actual history.
   Transport, complete in based curvatures and cut at
   $\delta'_j b_s$ as in Match §1. In Taylor coefficients
   the tail and the winding costs are covered by (3).
   Make the constant-reading corrections and the two signed
   kinetic copies there. On the output the latter use
   $m=\lceil L(J_s)^{1/3}\rceil$ and $q_{f,s}$, so their
   norm multiplier is bounded by
   $C_j e^{A m}(q_{f,s}+e^{-A m})$ by Step §3 at the
   prescribed output exponent $A$. Their signed difference
   on a changed mask is retained. The enlarged paths of
   the $J_{s+1}-1$ boxes are included in the guards by
   Step §1.
2. For a varying marked factor on a common chart, take out
   the constant open pair with its output transports.
   It factors out of the exponential, as in Running §3.
   The first two Taylor terms of the rest are its stationary
   derivatives, its unit conditional second moment divided
   by $\beta_{s+1}$ and the covariance of the first
   derivatives. The linear mean is the same for every
   stationary tag after root fixing. The other terms of
   order two are the wave and the flat transfer of the
   corrections, including
   $\mathcal T(WF)-(\mathcal T W)(\mathcal T F)$.
   The unused scalar correction has zero product in a
   connected term with the extracted constant, and costs
   $p_s g^3$ with the varying part by Regular (1).
   Taylor errors on the common chart use the order-eight
   fixed-kernel bounds of Spin history, with three weak
   factors either from Taylor's formula or from the
   normalized derivatives. The product of the fixed
   powers in §2 and the one-step polynomials of Match §2
   is permitted by Step (4). On forced lists keep the
   actual branch, use the temporary marked radius $g^4$
   of Running §3 and undo it after the seed gain. The
   interior Gaussian tails, changed guards and omitted
   lengths have the bounds of Regular (2) and (3) above.
3. The principal linear error has the two kinetic zeros
   for $R$ and the zero constant pair reading for $G$.
   Use the estimates of Running §§2–3 and Columns (2)
   in the six-derivative, two-moment norm. For the pair
   the gain $L^{-4}$ per child on this zero, times
   $L^{-1}L^4$, gives $L^{-1}$. Using the larger weight
   in the majorant at the two ends costs at most four
   on conversion of the pair units by Step (1).
   The norm of the leading realized pair in these
   units is bounded before $L,h$ for the division step.
   Indeed its undifferentiated flat part has the compact
   bound plus the first-difference recursion of §2,
   its guard has bounded cover, and its nonconstant
   part on a weak chart gains $p_s g$ by (3).
   The loop and tail terms gain $p_s g^2$. The
   inverse reading has norm at most two once the
   error in the second line of (4) before division is
   small. Subtracting the prescribed two columns after
   division therefore costs a pre-ratio constant times
   the preceding error. In particular there is no
   factor $S_s^\eta$ on the homogeneous $G$ term.
   An additional small hit, including a product with a
   correction from another column of the same linear
   operation, has the gain $p_s g$ of Match §3.
   This gives (4) by the two subtractions of Match
   (5)–(7), taking the maximum over the two inputs.

The bare remainder convention is Match §1, with zero
remainders before the first send. Increase $L(j)$ for
$C_j/L<1/4$, and then impose the delays of (3) and
Regular (2). Induction gives
$$
 \|R_s\|\le x_s^{-11/8},\quad
 \|G_s\|\le x_s^{-5/4},\quad
 \|\widetilde\lambda_s-(1+\alpha_s)1\|\le C x_s^{-5/4}.
                                                                    \tag{5}
$$
For the first line of (4) use $p_s g^{1/4}\to0$,
and for the second use $p_s x_s^{-1/8}\to0$. Both
small bounds hold on the entire schedule by delay.
In particular $\sum_{r\le s<N,\ \mathrm{steps}}(|\alpha_s|^2+x_s^{-5/4})$ is
uniformly bounded. Products of the matrices
$e^{-\alpha_s}\widetilde\lambda_s$ and their inverses
are bounded in norm, since each differs from the
identity by at most $C(|\alpha_s|^2+x_s^{-5/4})$.
No simultaneous diagonalization of the actual fitted
steps is needed.

## 4. One endpoint comparison

Undo the divisions of both exact implementations at the
fixed reference $r$. Take the same pair reading of the
logarithmic derivative at flat links on the two smallest
opposite signed diagonal frequencies, as in Running §3
and Match §5. Let $Y_r,\widetilde Y_r$ be the resulting
two-by-two matrices for the two normalized outputs,
with the mass signs in both columns. The exact identity is
$$
 Y_r\lambda_r\cdots\lambda_{N-1}
     =\widetilde Y_r\widetilde\lambda_r\cdots
                                \widetilde\lambda_{N-1}.           \tag{6}
$$
Each representation starts with the two identical raw
columns at $N$, uses the same inverse length ratio at
each child and sums over all translates. The effect of
restoring any added comparison or changed placement
is canceled by its retained difference. This is the
identity of integrated tangents before testing in Match
§5, applied to each input separately. At flat links there
are no exceptional entries, the empty coefficient in the
excitation algebra is nonzero and a variation of the
common scalar cannot change this two-slot logarithmic
derivative. The signed frequencies give exactly cancelling
translation phases. Equation (6) concerns a test of a
coefficient on a regular chart, without a division by
a fluctuating Pfaffian.

Both matrices on the left of their respective products
are within $1/2$ of the identity. In fact their short
constant readings equal one on the assigned sign and
zero on the other. In replacing that reading, the
phase and free projection errors cost $C'_j/n_r$ by
one position moment. The regular long tail costs
$C_j e^{-\lceil L(J_r)^{1/3}\rceil}$ by the excess
cover exponent. For $Y_r$ use Columns (5), and for
$\widetilde Y_r$ the pre-ratio bound in §3 and (5).
Take the constants for this fixed order before its
ratio and then the minimum side, as in Scalar (4).
This yields the operator-norm claim simultaneously
for all four entries. Thus (5)–(6) imply
$$
 \left|\log\|\lambda_r\cdots\lambda_{N-1}\|
       -\sum_{\substack{r\le s<N\\\mathrm{steps}}}\alpha_s\right|
           \le C .                                                \tag{7}
$$

Finally apply Pole (4) to the zero-wave tree on each
individual step as in Elimination (8). For the incoming
local term the principal smearing weight is
$L^{-1}h_L(p/L)^{2(J_{s+1}-1)}$ by Spin history (2),
and the incoming mass is divided by $L$. These give
the same incoming mass and kinetic tests at $p/L$.
Nonprincipal aliases vanish, and a wave has zero
mass-minus-kinetic test. The uncorrected conditional
coefficient is exactly Square (2), by (1) there.
Consequently
$$
   \alpha_s=P^{\rm loc}_{s+1}-P^{\rm loc}_s
                         +u_s/\beta_{s+1}.
$$
The local tests use the same calculated arrays at a
shared level. Their magnitudes are bounded by
$C S_s^{1/16}/x_s$ by [Pole §3](overlap_window_pole_dec25.md),
the bounds of §2 and (3). This uses one internal
propagator with at most one mass derivative, integrable
as $1+|k|^{-2}$, and two moments of the regular factors.
They telescope without any cost per change of order.
Equations (1) and (7) prove (2). They also give
$|\alpha_s|\le C S_s^{1/16}/x_s$, a bound used below
only through powers smaller than every positive power
of $x_s$. No formula for the finite part of $u_s$ was
assumed.

## 5. Identifying the scale on the increasing schedule

For the same choice of delays there are positive constants independent
of the final depth such that
$$
  \boxed{\displaystyle
  C^{-1}\frac{a_N x_r}{x_N}\le q_N\le C\frac{a_N x_r}{x_N}.}           \tag{8}
$$
The fixed reference, initial coupling parameter and selected physical
period are allowed in the constants. Here $x_s$ is exactly the reference
of Step §1. We prove this with one boundary term at each of the two
ends of the product.

Use [Gauge (1)–(5)](overlap_window_gauge_dec25.md)
and [Elimination (2)–(9)](overlap_window_step_dec25.md)
on the actual mass tree. Write $J_s(\rho)$ for the cut mass response
of Gauge §1, with the order of the level understood separately from
this function. The constant term
$$
   j_s=\lim_{\rho\downarrow0}
         \left(J_s(\rho)-\frac3{\pi^2}\log(1/\rho)\right)
   \quad\text{exists},\qquad |j_s|\le C S_s^{1/16}.                 \tag{9}
$$
Indeed Spin history (1)–(5) gives the principal slope and inverse
estimates in [Pole (3)](overlap_window_pole_dec25.md) on the
current free band. The constant signed reading of the mass at zero
is unchanged by the child count in §2. The zero-momentum one-gluon
vertex is the derivative of this same band under a site rotation
as in Gauge (3). In Gauge (2) only a derivative of the internal
inverse can give the fourth inverse power of momentum. Stationary
history §§1–3 supplies the summable gauge jets and the flat
curvature metric of November Theorem 8.1, with value one at zero.
The estimate in Gauge §2 after removing that power uses the first
two position moments of the two gauge jets, the mass jets and
the flat inverse bounds. These cost at most $C S_s^{1/16}$
by §2 above with the budget divided among the finite products,
and by Step (3) for the remaining constants, including reciprocal
radii. Thus, after subtracting
$$
    8(2+4\omega_0^2)|k|^{-4}\,\mathbf1_{|k|<1}
       \quad\text{from the integrand in }d^4 k/(2\pi)^4,
       \qquad \omega=k/|k|,
$$
the remainder has absolute integral at most $C S_s^{1/16}$.
On the small ball its bound is $C S_s^{1/16}|k|^{-3}$.
Off that ball use the inverse bound away from zero, increasing
the fixed constants before delay. In the displayed singular
term the slab cut $|k_3|>\rho$ gives the radial integral
$\max(0,\log(|\omega_3|/\rho))$. Its difference from
$\log(1/\rho)$ is bounded in modulus by
$|\log|\omega_3||$, integrable on the unit sphere, and tends
to $\log|\omega_3|$ almost everywhere. Its leading angular
coefficient is
$8(2+4/4)2\pi^2/(2\pi)^4=3/\pi^2$.
This proves existence in (9) including the finite part of the
chosen cut.

At each step individually apply the two Gaussian decompositions
of Elimination §§1–3 with fine cut $\rho$ and coarse cut
$L_{s+1}\rho$. The vertex of the external multiplier on that
step is the one of Spin history (2), with power $2(J_{s+1}-1)$.
It has value one after the length conversion on the principal
alias at zero. The corresponding variations have at most one
free pole at fixed cut, and vanish under Pole (5). The other
aliases are regular at the external origin. The extra folded
slabs disappear by Elimination (7) at fixed ratio. The error
on the conditional covariance disappears by Elimination §4
since its internal bound $C'_j(1+|k|^{-2})$ is integrable
for each fixed step. At stationary input the **outgoing**
mass tree is exactly the next cut tree by §2. No comparison
of two constant-order histories is involved. Removing the
cut at this step, (9) yields
$$
 u_s=\lim_{\rho\downarrow0}
      \{J_{s+1}(\rho)-J_s(L_{s+1}\rho)\}
       =\frac3{\pi^2}\log L_{s+1}+j_{s+1}-j_s .                    \tag{10}
$$
In particular $j_s$ is the same on the two sides of a change
of order, since the incoming tree used there was obtained from
the actual finer history. Any auxiliary side limit here is
taken before the external soft limit, as in Square §3.

By Stationary history (1), Step (5) and Weights §1,
$\beta_s\ge x_s/2$ and
$|\beta_{s+1}-\beta_s|\le
 C(1+\log L_{s+1}+(\log x_{s+1})^{1/100})$. Therefore
$$
\begin{aligned}
  \sum_{\substack{i\le s<t\\\mathrm{steps}}}
             \frac{j_{s+1}-j_s}{\beta_{s+1}}
  &=\frac{j_t}{\beta_t}-\frac{j_i}{\beta_{i+1}}
      +\sum_{\substack{i<s<t\\\mathrm{levels}}}
             j_s(\beta_s^{-1}-\beta_{s+1}^{-1}),\
  \left|\sum_{\substack{i\le s<t\\\mathrm{steps}}}
             \frac{j_{s+1}-j_s}{\beta_{s+1}}\right|
  &\le C\left(x_i^{-3/4}+
       \sum_{\substack{i<s<t\\\mathrm{levels}}}x_s^{-3/2}\right)
      \le C' x_i^{-1/2}\qquad(i<t).
\end{aligned}                                                       \tag{11}
$$
Here $S_s^{1/16}$ and the increment bound are each at most
$C x_s^{1/4}$ and successive $x_s$ are separated by a positive
constant. Use Weights (1) on the logarithmic term of (10).
For every interval the difference between the sum of
$u_s/\beta_{s+1}$ and $\log(x_t/x_i)$ is bounded by a single
constant. Substitution in (2) proves (8).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
