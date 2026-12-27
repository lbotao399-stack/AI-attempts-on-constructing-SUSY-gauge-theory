# Reflected products under simultaneous variation of the block ratio and slot weight

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7.1, 16.1, 48, 118.3, 120, 125–127
and the hypotheses of the indicated estimates.
All physical words are evaluated in the original
massless adjoint overlap integral with antiperiodic
spin on each axis and periodic links.

* [Common schedule §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Stationary history §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Integration §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns §§1–4](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products §§1–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Derivatives §§1–4](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.
* [Fixed reflection §§1–4](overlap_order_reflection_dec26.md)
  **9faaedec5696cb970fcdb082f1bddbe3b5ec9658**.
* [Fixed vacuum §§1, 3](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Plane (1)–(6)](overlap_gram_plane_dec25.md)
  **c278ff8605df25b6f17d1f8dacf7f1de356e0ef6**.
* [Heat §§1–4](overlap_gram_heat_dec25.md)
  **811a954fedcb13e86aaf8f6061994c41a71e7e8d**.
* [Pair §§1–3](overlap_gram_pair_dec25.md)
  **f8e37c74f3b0824ec0fa15703b84bb6d34f30b28**.
* [Step §§1–2](overlap_gram_step_dec25.md)
  **a5ec21f813f8f210c6b1e30ad582369af11bfd24**.
* [Trajectory §§1–3](overlap_gram_trajectory_dec25.md)
  **5c3727ff1185af4b98344a529ba2c0a42b27eb85**.
* [Division §§1–3](overlap_gram_division_dec25.md)
  **2b7cb72a53c6974dfa4e8ec8715ca732257c0b6f**.
* [Buffer §§1–3](overlap_gram_buffer_dec25.md)
  **14c4ebce9b5a33ac1f97f09c6948b71512718cbf**.
* [Current §§1–4](overlap_gram_current_dec25.md)
  **7ecbab3ee4ef257b869ea60f1e3562b8c0e60005**.
* [Density (1)–(3)](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Lifts §§1–3](overlap_occupied_lifts_dec24.md)
  **fe1f110e8e3131c4253062172201c54d73afc2d4**.
* [Repair §§1–3](overlap_occupied_repair_dec24.md)
  **675aca93ccc4f06c717cfcd21657901feff34368**.
* [Signed instructions §§1–2](overlap_spin_repair_dec25.md)
  **6bf8084a4db06129c35acf754e2be2dc60282466**.
* [Hierarchy §§2–4](overlap_antiperiodic_hierarchy_dec25.md)
  **d952bce1348f10fc89a440d6ccea41c82a26e0b8**.
* [Small boxes §1](overlap_division_small_dec24.md)
  **f96d956f87a57a263ab083e8f49b8460e0f8896c**.
* [Reset (1)–(7)](overlap_occupied_reset_dec24.md)
  **24c9d1a2838b102f244d857bf10b0a29ab61f043**.

## 1. The target at fixed period

Take a selected period $d$ of Common
schedule. In this note the levels $s$
and depth $N$ are those of its second
integration, with $L=L_{s+1}=L(J_{s+1})$
on a given step. Let $\Theta$ be the
physical reflection of Plane, reversing
field order. Choose an axis and a plane
at $(k+1/2)a_0$ on that axis, with
$k$ integral. The other plane is half
a period away. Take a finite list of
words in Products, with Derivatives (8)
allowed, whose physical test supports
are strictly in the positive half.
One can include the centered auxiliary
observations of Buffer §1 with the
level-dependent margin in §5 below.
The assertion is for gauge-invariant
words and includes both parities.

**Claim.** On every subsequence on
which the physical entries converge,
the limiting matrix of the words
$(\Theta F_i)F_l$ is positive semidefinite.
More precisely each such finite matrix
at the physical cutoff is within
$$
     C_{d,t}\,2^{-(N-t)}
        + C_{d,s} M_{s,t-1}^{-1/20}                               \tag{1}
$$
entrywise of a positive semidefinite
matrix for all sufficiently large
fixed $t$ and then all sufficiently
large $N>t$. Here $s$ is a fixed upper
level of the auxiliary observations,
zero if none. Constants may depend on
the fixed list. The second constant
is independent of $t$. We take the
upper limit in $N$ before sending
$t$ to infinity. This avoids needing
any estimate of the first constant
uniform in a growing level.

Use the actual terminal displacement
$\delta=\beta_0-x$ of the second
integration at this cutoff and period.
It has $|\delta|<r_0/40$ by Common
schedule (2), where $r_s=x_s/(1+\log x_s)^{30}$.
The comparison integral uses the ket
of Plane (1), with real comparison
mass $v_N/h_N^2$, Wilson heat parameter
$u=b_N$ and its own fitted positive
gauge parameter. In particular the
mass of the **physical** bare action
remains exactly zero.

**Heat input.** At the starting index
$j=J_N$ use Heat (1), (4) and Fixed
reflection §1 with the current orders
$R_N=J_N+1$, $P_N=J_N-2$. We record
the uniformity needed here. At every
rank the two eigenvalue cases in the
paired basis leave the scalar
$\exp(u\operatorname{Tr}|H|/2)$ and
the two excitation tensors from
$e^{-2u|H|}$, for the Wilson matrix $H$.
This is an equality on the entire
plaquette support without an inverse
of the overlap operator. The extension
off it uses the grouped powers of
$1-H^2/256$. Fix $511/512<q_0<q_1<q_2<1$
as in Heat §2. At most $R_N+2$ groups
lose their strict bound on differentiation.
Thus even with the extra position moments
the $n$th power costs
$C_j(1+n)^{C_j}q_0^n\le C'_j q_1^n$.
The series on $|z|=q_2$ sums absolutely
in both endpoint estimates with the
heat gain $e^{-32u\sqrt{1-q_2}}$ on the
two tensors. Trace terms with the value
at identity removed have a vanishing
first variation there by color. Their
short cost is $C'_j u(1+b_N)^{C'_j}t_N^2$,
using a second derivative for the value
and first derivative and two small
directions for higher derivatives.
Use $C'_j u e^{-c'_j b_N}$ on the
remaining lengths. Here $c'_j>0$ is
chosen before delays.

On failed tests use the full value,
charging $C'_j u(1+b_N)^4$ in the
exponent per flag by Heat (3).
The ordered conjugations in Heat (4)
have cost $\exp(C'_j |S| e^{-c'_j u})$
on changed set $S$, by the two endpoint
bounds and the simplex divisors there.
Reduce repeated signed coordinates in
the entire ordered comparison list before
decoration. Keep the left repaired
excitation in the same exterior algebra,
and all changed and unchanged decisions
on their actual records. These estimates
and the ordinary startup of Integration
§2 bound the regular residual by
$x_N^{-1} S_N^{K_0(j)}$ after removing
the indicated constants, for a finite
$K_0(j)$ fixed before delay. The
exceptional terms retain a bound
$C'_j e^{-c'_j S_N^2}$. In fact the
per-flag trace exponent divided by
$S_N^2$ can be made arbitrarily small
by Integration (3)–(4), and the
nonzero heat rates permit absorbing
every specified power of $x_N$ in
$e^{-c'_j b_N}$ after decreasing the
rate. Keep the raw exponential
$e^{v_N B/h_N^2}$ on the left as in
Step §1, with $B$ of Plane (1).

Choose the allowances
$$
 W_s=w_s+2^{-(N-s)} x_N^{-1}S_N^{K(J_N)},
   \qquad w_s=x_{s+1}^{-1/2}t_s .                                   \tag{2}
$$
The exponent $K(j)$ is chosen after
the polynomial for the rough first
step in §2, before delays. It can
vary with the starting index. Require
$S_N^{K(J_N)}\le x_N^{1/8}$ at each
possible start, and $w_s\le x_s^{-7/8}$.
The scale bounds of Integration apply
to this finite list of requirements
at each index. Hence
$$
       w_s\le W_s\le 2 x_s^{-7/8},
       \qquad 1/2\le W_{s+1}/W_s\le2 .                             \tag{3}
$$
Indeed $w_{s+1}/w_s$ lies between
$1/2$ and one by adjacent comparability
and monotonicity of the link units,
and the second term doubles. No
comparison between the exponents at
two consecutive starting indices
was made.

## 2. Transmission of the missing pair

Let $j=J_{s+1}$. On the trial domains
$|\beta_l-c_l|\le2r_l$ of Integration
§4 use the same centers $c_l$.
At $s+1<N$ take the regular residual
$E_{s+1}$ and exceptional array $K_{s+1}$
of Step §1 with norms at most $2W_{s+1}$,
subject to the short zeros there.
Here $K_l$ with a level subscript
is an array, distinct from the exponent
in (2). Use both even charges, and
the symmetry conditions complexified
from the real tensors. Take the
additional regular term $v_{s+1}U_{s+1}$
on identical predicates with the
formal stencil of Pair §1 in its own
slot units. At the first step use
the raw exponential and residual
of §1 instead. For the one-step
bound allow
$$
               |v_{s+1}|\le 2W_{s+1}/L .
$$
Write $E'_s,K'_s,z_s,\Delta_s$ as in
Step (3), using the outgoing short
cutoff and the two mesh tests of
Integration. Read $v'_s=P_3^{\rm sc}E'_s$
in the outgoing units. We claim
$$
 \begin{aligned}
  \|E'_s\|+\|E'_s-v'_sU_s\|+h_{s+1}^2|z_s|+t_s^2|\Delta_s|
        &\le C_j (W_s/L+L|v_{s+1}|),\\
 |v'_s-\lambda_s v_{s+1}|
        &\le C_j (W_s/L+|v_{s+1}|),\\
  \lambda_s&=L(h_s/h_{s+1})^2,\qquad L/4\le\lambda_s\le L,\\
   \|K'_s\|&\le C'_j e^{-c'_j S_{s+1}^2}.
 \end{aligned}                                                      \tag{4}
$$
In particular the first two constants
are chosen before the ratios, for both
possible outgoing indices.

**The constant and linear terms.**
Use Pair §1 on the lifted bands of
Spin history. At zero momentum the
same-type particle pair and hole
pair each have one alternating
coordinate in spin and one invariant
color contraction. The real structure
and a spatial reflection identify
these coefficients. Their equality
persists on complexification. The
stencil in units $h_s^{-2}$ has
reading one, with the reading using
$h_s^2$. For each of the two types
the projected residual symbol $A$
satisfies $A(p)=Q(p)A(p)Q(-p)^T$ with
its own projection $Q$ as in Pair §1.
After the constant is removed, each
first derivative lies in the two
zero bands. Full inversion is proper.
It acts by the same chirality sign
on the two factors and reverses the
momentum derivative. Hence the latter
vanishes. This argument uses the
actual incoming projection for the
input zeros and the actual outgoing
one for the new zeros.

The complement transmission in Pair (1)
therefore gains $C_j/L$. In detail,
at displacement $d\le L$ use two
differences of one end of Spin history
(7) and the reverse absolute sum
on the other, at cost
$C_j d^2 L^{-3/2-2}L^{5/2}=C_j d^2/L$.
For $d>L$ and $P=J_s-2$,
$$
   L(1+d/L)^P+L+d\le C_j L^{-1}(1+d)^P .
$$
The transpose in bilinear order does
not change these bounds. The same-type
terms have no internal contraction.
The other terms and their gradient
and support changes use Integration
§2 with these orders and the same
two short cutoffs as Columns §2.
For the prescribed stencil itself
apply the two-open-slot calculation
there or Pair §3. The constant at
one child uses $L^{-3}$, because the
principal alias has exactly $L^{-3/2}$
on both ends. This also holds on the
raw third list at the first step.
Multiply by $L^4$ children and
$h_s^2/h_{s+1}^2$ for the reading.
The leading transmission is thus
$\lambda_s$, and the remainder costs
$C_j|v_{s+1}|$ since the per-child
error is bounded by $C_j L^{-4}$
times the coefficient. The common
ball and its indicator corrections
are those of Columns §2. This
argument also holds on the complex
coupling disks by the integrated
Gaussian estimates of Integration,
with the normalized integral of the
complete numerical Gaussian equal
to one. The tests and all thresholds
are held fixed.

**Other terms.** Put $y=x_{s+1}$ and
$g=y^{-1/2}$ in this estimate. The
inherited hit before local polynomial
losses is bounded by $C_j W_{s+1}$,
apart from the separately estimated
startup. After delay these bounds are
less than $g$ by (3), also with the
fixed-ratio losses needed in the two
connected sums. To use the expansions
beyond the smaller balls in Integration
(5), distinguish one inherited type
of cost $\eta$ and use the argument
of Step §2. Increase that type to a
small inverse polynomial in
$1+b_{s+1}+S_{s+1}$ and the remaining
bounds from $g$ to the same allowance.
It pays the two margins in the tree
sums at these orders. Undo the increases
on the distinguished vertex and one
other vertex to obtain $p_s g\eta$,
where $p_s$ is a scale polynomial
of Integration (4). For a second
occurrence of the type use $\eta\le g$.
A forced occurrence without such
a second vertex has the assigned
seed gain of Integration §2. This
gives the estimates for all but
single regular occurrences and
keeps the exponential flag gain on
the output packing. The extra raw
list is used only at the first step,
with repetitions of a signed coordinate
removed before the absolute sums as
in Pair §3.

For the first residual without short
zeros the rough bound is
$p_{N-1}x_N^{-1}S_N^{K_0(j)}$.
The polynomial is the one-occurrence
bound before using (2), independent
of the choice of $K(j)$. Choose
$K(j)$ large enough above $K_0(j)$
and its polynomial degree and delay
so that this is at most $W_{N-1}/L$.
At other steps the short estimate
and (3) give $C_j W_s/L$. Terms with
no inherited input use Integration
(6), bounded by $w_s/L$ after delay.
The extra small factors just estimated
fit below $W_s/L$ by (3) and
Integration (3)–(4).

**Fitting.** With
$\alpha=W_s/L+L|v_{s+1}|$ use
$h=h_{s+1}$ on both ends until
the final change of norm. The
zero-wave estimate is $C_j\alpha$.
The proof of Integration (7) on the
wave disk uses the same opposite-type
stencil and the error $p_s g|z_s|$,
since the incoming bounds remain
below $g$. Take the disk of radius
$32 C_w C_j\alpha/h^2$ or the common
upper bound obtained from the trial
domain. Its fixed point satisfies
$h^2|z_s|\le C_j\alpha$ as there.
The fitted stencil and the two
restored slope stencils have no
same-type reading. The other change
$p_s g|z_s|$ fits below $W_s/L$.
For the scalar adjustments keep the
sign $\Delta_s=d_{\rm loc}-d_q$
of Integration (8). Their coefficients
cost $C_j\alpha/t_s^2$, and their
regular increments cost $C_j\alpha$.
On failed tests use Step (4),
retaining the first power of $t_s$
in the clipped difference of the
classical terms. It gives a hit
at most
$$
 C'_j(1+b_{s+1})^{C'_j}\alpha/t_s
           \le 5 C'_j(1+b_{s+1})^{C'_j}W_s/t_s .
$$
This is small by (3), since
$W_s/t_s\le2x_s^{-3/8}/S_s$.
The flag gain is preserved. Reduce
the output slot weight to $h_s$
and split out $v'_s U_s$ on the
identical predicates of the two
copies. This proves (4) with the
short zeros for the next step.
The bounds on the complex disks
give holomorphic maps of the
trial coordinates by the same
absolute sums and stepwise wave
inversion. The real section is
preserved.

## 3. Weights for the two directions of iteration

Set $v_0=0$ and consider the simultaneous
update of Trajectory (1), now
$$
 \begin{aligned}
  E_s^{\rm new}&=E'_s-v'_s U_s,\qquad
  K_s^{\rm new}=K'_s,\\
  v_{s+1}^{\rm new}
       &=\lambda_s^{-1}
            \big(v_s-(v'_s-\lambda_s v_{s+1})\big),\\
  \beta_l^{\rm new}
       &=c_l+\delta+
               \sum_{\substack{0\le s<l\\\mathrm{levels}}}
                         \Delta_s .
 \end{aligned}                                                      \tag{5}
$$
The inputs are simultaneous trials.
The quantity within the inner
parentheses is estimated as one
remainder in (4). Choose numbers
$A_j\ge1$ before the ratios, as
specified below. In the maximum norm
use the following four coordinates
where present:
$$
 \frac{\|E_l\|}{W_l},\qquad
 \frac{\|K_l\|}{W_l},\qquad
 \frac{A_{J_l} L_l |v_l|}{W_l}\ (l\ge1),\qquad
 \frac{|\beta_l-c_l|}{r_l}.                                        \tag{6}
$$
The mass weight $L_l^{3/2}$ from
a fixed ratio alone would give in
the transport of $v_s$ a factor
$\sqrt{L_{s+1}}/L_s^{3/2}$ at a
transition. The ratio requirements
of Common schedule need not bound
this factor.

**Local contraction.** At input size
two the cost of the first output
of (5) is at most $C_j(1/L+4/A_j)$
by (3)–(4), and the second has a
uniformly small normalized cost by
the exponential bound and $W_s\ge w_s$.
For the mass update at $s\ge1$ use
$i=J_s$, $j=J_{s+1}$ to get
$$
 \begin{aligned}
  \frac{A_j L|v_{s+1}^{\rm new}|}{W_{s+1}}
   &\le 4A_j\left(
       \frac{2W_s}{A_i L_s W_{s+1}}
       +\frac{C_j W_s}{L W_{s+1}}
       +\frac{2 C_j}{A_j L}\right)\\
   &\le \frac{16A_j}{A_i L_s}
                  +\frac{8 C_j(A_j+1)}{L}.
 \end{aligned}                                                      \tag{7}
$$
At $s=0$ the first term is zero.
Choose $A_j$ with $4C_j/A_j<1/256$
and then choose $L(i)$ to give
$16\max(A_i,A_{i+1})/(A_i L(i))<1/256$,
$8C_i(A_i+1)/L(i)<1/256$ and
$C_i/L(i)<1/256$. Thus all three
outputs have cost at most $1/64$.
These are lower bounds only and are
compatible with divisibility of the
exponents of successive ratios. The
constants $C_j$ were fixed in (4)
for $|v_{s+1}|\le 2W_{s+1}/L$, before
the $A_j$ were imposed.

**Couplings.** Take $d_s=C_j W_s/t_s^2$
bounding $|\Delta_s|$ in (4) on the
same ball, increasing $C_j$ if needed.
Since $x_N^{-1}S_N^{K(J_N)}\le x_N^{-7/8}$
and $x_s\le x_N$, we have
$$
 d_s\le C_j/S_s+
                  C_j 2^{-(N-s)}x_s^{1/8}.
$$
The first summand is at most
$(r_{s+1}-r_s)/256$ after delay,
by the derivative of
$y/(1+\log y)^{30}$ and Integration
(3)–(4). Require $C_j\le x_s^{1/8}$.
Then
$$
 \sum_{\substack{0\le s<l\\\mathrm{levels}}}d_s
    \le (r_l-r_0)/256+2^{-(N-l)}x_l^{1/4}
    \le r_l/64 .                                                    \tag{8}
$$
The last inequality holds uniformly
by taking $x$ large. This treats the
possibly large individual gauge shifts
near the heat input without comparing
powers $K(j)$ at different indices.

On common trial lists extend all
missing entries by zero and impose
the linear symmetry and short
conditions of Trajectory §1.
At size one use a complex line of
radius one in any unit direction,
first at smaller radii. The bounds
on the size-two domain give Lipschitz
constant at most $1/64$ for each local
output in (6), with respect to its
local arguments, and $d_s$ for
$\Delta_s$ in the normalized inputs
of level $s+1$. Thus (8) also gives
$1/64$ for the coupling updates.
The constant displacement in (5)
costs at most $1/40$. This is a
self-map and contraction on the closed
unit ball. On the finite history the
absolute weighted sums are complete
with the specified regular derivative
bounds, using integration of derivatives
on chart segments to recover the
derivatives of the uniform limits as
in Trajectory §2. The resulting fixed
point has $v'_s=v_s$ and the correct
coupling equations on adjacent levels.
Real data give a real $v_N/h_N^2$
and positive bare gauge parameter.
For the physical startup all $v_s=0$
by charge modulo four and the original
trajectory solves the same equations
with that startup. In particular the
change in the comparison mass has not
been made to the physical trajectory.

**Agreement at fixed resolution.**
Let $e_l$ be the maximum difference
of these two solutions at level $l$
in the coordinates (6), using zero
centers on differences. It is at
most two. The two updates agree as
functions away from the first input.
In the maximum of $2^{N-l}e_l$,
a local Lipschitz estimate incurs at
most two for adjacent levels, and
the change of a $\Delta_s$ in the
coupling output at $l$ incurs only
$2^{s+1-l}\le1$. The two potentially
changed levels $N,N-1$ cost at most
four directly. The maximum is therefore
bounded by the larger of four and
$1/32$ times itself. It follows
that with a tilde for the comparison
solution
$$
   e_l\le4\,2^{-(N-l)},\qquad
   h_{s+1}^2|\widetilde z_s-z_s|
       \le C_j W_s\,2^{-(N-s)} .                                   \tag{9}
$$
The wave bound uses (4) and the same
Cauchy estimate for $s<N-1$, and
the separate bounds at the first step.
The constants extracted in the two
integrals need not be close.

## 4. Division and two fixed levels

Write $V_l$ for the number of sites
at level $l$. Use $u_l$ of Integration
(5) and the respective constant on
the comparison side, including its
own heat entry. For the physical
vacuum $\mathcal Z$, Common schedule
(3) and Integration (5) give
$$
 \begin{aligned}
  e^{-u_l}\mathcal Z
    &\ge\exp\left\{-C V_0-
       \sum_{\substack{0\le i<l\\\mathrm{levels}}}
          C'_{J_{i+1}}(1+\log x_{i+1}) V_i\right\}
       \ge e^{-C_l V_l}.                                          \tag{10}
 \end{aligned}
$$
The onset may depend on $d$. At
each fixed $l$ the constant $C_l$
is independent of $d,N$ beyond
that onset. No product of uniformity
constants for infinitely many levels
is needed here.

Fix $t>s$ for now. Let
$f_t=e^{-u_t}\mathcal H_t$ be the
unmarked ket density at $t$ as in
Division §1, relative to the actual
reference probabilities on links and
tags. The same reference law at that
level serves both integrals, with the
same stationary terms and trial-independent
clipping and projection choices. By
Small boxes §1, Fixed vacuum (1) and
the current stationary bounds,
$$
  \|f_t\|_\infty+\|\widetilde f_t\|_\infty
       \le e^{C_t V_t},\qquad
  \|f_t-\widetilde f_t\|_\infty
       \le 2^{-(N-t)}e^{C'_t V_t}.
$$
Indeed the normalized reference wedge
has norm one, each projected creation
or removal operator has norm at most
one and the graph exponential costs
at most the exponential of the sum
of absolute entries. Its sums and
those of all gauge rows are bounded
per root at this fixed level regardless
of the finer order history. Bound
the regular and packing sums by the
unrestricted exponentials of their
anchored and hit costs. In a difference
distinguish one regular term, one
member of the disjoint packing, or
the changed inverse coupling multiplying
the bounded clipped price. By (9)
each distinguished cost is bounded
by $C_t V_t 2^{-(N-t)}$, including
the split-off pair. These are estimates
of the full exterior ket in the actual
held arguments.

The integral of the empty bra against
$f_t$ is $e^{-u_t}\mathcal Z$, by
the empty-bra identity in Fixed vacuum.
The corresponding comparison integral
is $e^{-\widetilde u_t}\widetilde N(1)$
and is nonnegative by Plane (2).
Both removed exponentials are real
and positive. At fixed $t,d$, for
large $N$, the difference of the two
compensated integrals is at most half
the physical one by (10). Thus the
comparison vacuum is positive. Divide
as in Division (2) to get
$$
   \left\|\frac{\mathcal H_t}{\mathcal Z}
          -\frac{\widetilde{\mathcal H}_t}{\widetilde N(1)}
   \right\|_\infty\le C_{d,t}2^{-(N-t)}.                            \tag{11}
$$
Only an integrated vacuum is divided
out. In particular the calculation
retains terms saturating zero modes
at zero empty coefficient on individual
configurations.

Use the **same physical** insertion
from Products at retained start $t$
on both kets in (11). Its full
operator sum is bounded at fixed
$t,d$ by Products (12), with all
its subtraction coefficients, even
those whose definitions use levels
below $s$. For any subsequent history
through $t$ the densities of the
real gauge draws at fixed arguments
are Density (3). Their total variation
difference on a step into $l<t$ is
at most
$8\kappa V_l|\beta_{l+1}-\widetilde\beta_{l+1}|$,
by differentiating the four link
prices per site in $[0,2]$, with the
fixed noise stiffness $\kappa$.
All branch predicates and likelihood
rules on identical arguments agree.
The actual column with $J_{l+1}-1$
box factors has norm at most
$L_{l+1}^{-1/2}$ before the wave,
by the uniform residue class of the
first box and the norm-one transports
as in Fixed vacuum (10). The wave
gives at most $2L_{l+1}^{-1/2}<1$.
By (9) a difference in a row of
the substitution at identical draws
costs at most $C_t 2^{-(N-t)}$ for
unit input norm after telescoping
the finitely many levels. Alternating
evaluation of bounded rows has the
product norm bound by the Gram
determinant. Alternatively the
whole fixed-dimensional exterior
substitution is a polynomial in
the entries of its column. These
estimates and (11) bound changes of
the normalized retained words by
the first term in (1), including
bounded Borel dependence on the
recorded observations.

For the physical integral compare
the retained and microscopic starts
on the same **combined list** down
to the fixed observing level $s$.
Use the normalized density of Density
§1, with all the scalars included.
At $s$ the changed marked arrays
cost at most $C_{d,s}M_{s,t-1}^{-1/20}$
by Products (6), (10). The sum
of differences of remaining scalars
from steps at or above $s$ uses
Products (9). Pending local scalar
counterterms from steps below $s$
are a finite sum. Each has the same
bound by Products (6), the Taylor
polynomial estimate used in Products
(12), and $\omega_l\le\omega_s$ for
$l\le s$. For both starts all of
these arrays and scalar sums have
a separate bound at fixed $s,d$
independent of $t,N$. In the expansion
of a fixed coefficient into partitions
distinguish one changed factor and
use these bounds on the others,
the absolute packing estimate above
and (10) at $s$ on the common unmarked
factor. This gives
$$
 \|\mathcal H_{s,t}-\mathcal H_{s,N}\|_\infty
               \le C_{d,s} M_{s,t-1}^{-1/20} ,                     \tag{12}
$$
where the two-index densities are
already divided by the physical
vacuum as in Density (1). Subsequent
applications of bounded auxiliary
rows and conditional measures preserve
this order. This proves the second
error in (1). No inverse response
matrices of the physical and heat
integrals have been compared.

## 5. The two halves

**Reflection on the label spaces.**
Use the signed permutations about a
root and the multiplicative operator
reflection $\Theta_p$ of Plane §2.
At the time axis a centered $X$ goes
to $\mathrm i C\gamma_4 X$ at the
reflected site with the appropriate
lift. Use the rotated frame of
Hierarchy §4 on another axis.
A clover acquires the product of its
two axis signs and a covariant
difference its direction sign. This
follows by mapping the paths and
the coordinate-order average. On
a term of $k$ ordered spinors the
physical reflection within the label
therefore has the same conjugation
and spin matrices with factor
$$
      \mathrm i^{\,k-(k\bmod2)}=(-1)^{k(k-1)/2}.                    \tag{13}
$$
This is the order reversal inside
one field. In the coordinate convention
of Products (1), the raw spinor letter
of a reading is $X$. If the input is
instead written as a field-order
monomial in the centered Berezin
letters $\psi$, Words (3) contributes
the factor $\mathrm i^{k-(k\bmod2)}$
to its coefficient in a single
source-exponent reading, in addition
to the real unit conversion there.
For example $\psi_\alpha\psi_\beta$
is represented in field order by
$-X_\alpha X_\beta$, and a single
$\psi_\alpha$ by $\mathrm i X_\alpha$.
One must convert a mixed vector on
each type. The derivative choice
commutes with this conversion since
it preserves spinor count.

All actual choices at each step have
the symmetries of Fixed vacuum §3.
In particular signed coordinate orders
in the gauge frame objective are
averaged, the eligible axial choices
are permuted with their probabilities
and each fermion forest is carried
with its actual heights. The signs on
a reversed bond use the same draw
inverted. The clipping identity in
Repair (1), the signed instruction
law and the spin-independent adjoint
transports on the $J_{s+1}-1$
averages are covariant on both
branches. The fitted real numbers
are held fixed. The band projections
exchange as in Lifts §§1–2. Use the
signed averages of the linear and
multilinear placement identities
**before** substitution, including
changes of indicators, assignments
to failed sites and the common
root chosen among incident parents.
Every choice is made on the actual
arguments of the term. All cost
estimates used the unrestricted hit
bound before these convex shares.

Thus the radial maps, the averaged
stencil right inverses and the
uniquely determined maps in Columns
(4) intertwine the operator actions.
So do the lifts and ordered inverse
maps by the chain rule on profiles.
The references of Products (2)
depend on weights and list size.
Their recursions (3)–(5) and the
scalar rules of (8) are equivariant
by induction on subsets. For the
latter the short criterion is
invariant, the central child maps
to the central child and the Taylor
order is the total one. Derivatives
(8) preserves these rules. All
levels have a common reflected
block geometry for the indicated
plane since every ratio is odd.

For an ordered list $I$ let $b_I$
count the odd external labels, $R I$
apply their physical reflections
without yet reversing the list,
and $H_I$ be the coefficient with
the sources on the left. As in
Current (1)–(3), with $A_I$ the
field-order operator,
$$
 \begin{aligned}
   \Theta_p H_I&=\mathrm i^{b_I}H_{R I},\\
   A_I&=\mathrm i^{b_I}(-1)^{b_I(b_I-1)/2}H_I
               =\mathrm i^{b_I\bmod2}H_I,\\
   A_{\Theta I}&=\mathrm i^{b_I\bmod2}\Theta_p A_I .
 \end{aligned}                                                      \tag{14}
$$
Indeed the first identity holds on a
singleton by (13). On multiplication
the exponents add, the interchange
signs are real and every subsequent
subtraction carries the phase of the
whole incident set. For the last
identity the reversal of the list
costs $(-1)^{b_I(b_I-1)/2}$. On
opposite strict halves no counterterm
of the starting exponential can join
the two lists, by Products §4.
Consequently $H_{I,J}=(-1)^{b_I b_J}H_I H_J$
and $A_{I,J}=A_I A_J$. Extra centered
rows are included in the indicated
order as odd labels. These statements
include coincident labels in one half.

**Support.** Use the observations of
Buffer §1 at any fixed set of levels,
each read including both link endpoints,
all incident decisions and the
arguments of its coefficients. Enlarge
the step width in Products (11) to
include twice each independence range
at both ends, still within $b_l$ in
child units for the step from $l+1$
to $l$ by delay. One can require
a margin $B_l a_l$ for each read at
$l$, with $B_l=8 b_l$, since
$$
      L_{l+1} B_l-b_l\ge B_{l+1}+2 .
$$
This works at each of the two
planes. The new operator at $t$,
including its guard, has the needed
margin for large enough $t$ since
the profiles have a fixed positive
distance from the planes and
$b_t a_t\to0$. Numerical scalar
terms use no further gauge arguments.
Thus the two full regions have
independent conditional draws at
fixed finer links. Inside a half every
intersection uses the same choices.
Inducting from the coarsest reads to
the finest gives Buffer (1) on the
two entire words with the comparison
parameters. The transfer preserves
gauge invariance. This factorization
is before integrating the common
microscopic links.

On the time axis the comparison form
is positive by Plane (2)–(6). The
extra spatial seams pair identical
real signs inside the two time rows,
leaving the two crossing channels
unchanged. For a different axis use
the proper interchange with time
and an additional axis reversal
of Hierarchy §4. All four signs agree
and the underlying laws are covariant,
so the argument applies on that axis
as well. By (14) and the conditional
factorization, the comparison matrix
for the retained start is positive
semidefinite after the positive
division in (11). Equations (11)–(12)
give (1). Against any fixed finite
coefficient vector the absolute
quadratic-form error is at most (1)
times the square of its sum of moduli.
Take the upper limit of the error
first at fixed $t$ and then as
$t\to\infty$. Closedness of the cone
of positive semidefinite matrices
proves the claim, including Hermiticity.

The result is conditional on convergence
of the indicated physical entries.
There is no assertion of finite-cutoff
positivity of the physical overlap or
of positivity for nonlocal auxiliary
measurements without the stated margin.
The fixed-period argument alone does
not supply the volume limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
