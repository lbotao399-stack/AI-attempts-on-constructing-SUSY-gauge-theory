# Positive cut comparison for arbitrary fixed octet products

OpenAI Codex, 2027-01-01. Use the
[variable weights and two stops](../../research/overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md)
in [the positive kernel](paired.md) and [the octet solve](comparison.md).
Let $d$ be a selected period. For finitely many strict positive
half-words of extension, with descendants §2, use a link plane
$(k+1/2)a_0$ and the opposite one. Allow the centered auxiliary
history through a fixed level $s$ with the margins below, taking
$s=0$ if absent. At every sufficiently large fixed $t>s$ and
then all sufficiently large $N$, their divided Gram matrix is
within
\[
           C_{d,t}2^{-(N-t)}+C_{d,s} M_{s,t-1}^{-1/20}             \tag{1}
\]
entrywise of a positive semidefinite matrix. The second constant
is independent of $t$. This bound is for the massless trajectory.

## 1. Heat preparation at an arbitrary index

Keep $|\delta|=|\beta_0-x|<r_0/40$ from common §3. In the
comparison use heat length $u=b_N$ and extra real pair
$v_N B/h_N^2$. The physical mass stays zero. The scalar
and pair equality of paired §3 holds at every rank, with
the projection $P_1(V)$ on the actual bare argument.
For $1-H^2/49$ keep $97/98<q_0<q_1<q_2<1$ there.
Through $R_N+2$ derivatives and the moments $P_N$, at most
$R_N+2$ power groups lose their strict bound and the $n$th
power costs $C_j(1+n)^{C_j} q_0^n\le C'_j q_1^n$,
$j=J_N$. Thus the heat tensors retain the gain
$e^{-14u\sqrt{1-q_2}}$ in the weighted endpoint sums.
On good tests the traced terms after identity subtraction cost
$C'_j u[(1+b_N)^{C'_j} t_N^2+e^{-c'_j b_N}]$ by the zero
octet gradient. On failure the trace exponent costs at most
$C'_j u(1+b_N)^4$ per flag. As in paired §3 insert the new
tensors directly in the $P_1$ excitation list, with the raw
mass term still on the left. The other projection and transfer
column both use $F$. After delay the initial residual costs
$y_N^{-1} S_{y_N}^{K_0(j)}$, with exponential seed gain on
the exceptional part. Include the removed heat constant in
its own vacuum scalar.

After fixing the single-occurrence polynomial cost $p_{N-1}$
choose $K(j)$ above $K_0(j)$ so that this residual times
$p_{N-1}$ is below $W_{N-1}/L_N$ where
\[
 W_l=w_l+2^{-(N-l)}y_N^{-1} S_{y_N}^{K(J_N)} .
\]
This is possible since the polynomial uses finite powers of
$1+b_N+S_{y_N}$ at each fixed index. Require by delay
$S_{y_N}^{K(J_N)}\le y_N^{1/8}$ and
$w_l\le y_l^{-7/8}$. Then $W_l\le2y_l^{-7/8}$ and
$1/2\le W_{l+1}/W_l\le2$.

## 2. The two directions of the solve

At $s+1\to s$ let $j=J_{s+1}$, $L=L_{s+1}$ and use trial
bounds $2W_{s+1}$ on each array, $2r_{s+1}$ on the coupling
deviation and $|v_{s+1}|\le 2W_{s+1}/L$. Use the residual
short zeros, with one same-type pair split off in comparison
§1. All even charges are admitted. The post-fit $v'_s$ read
with $h_s^2$ and the residual $E'_s-v'_s U_s$ satisfy
\[
 \begin{split}
 \|E'_s\|+\|E'_s-v'_s U_s\|+h_{s+1}^2|z_s|+t_s^2|\Delta_s|
       &\le C_j(W_s/L+L|v_{s+1}|),\\
 |v'_s-\lambda_s v_{s+1}|&\le C_j(W_s/L+|v_{s+1}|),\\
 \lambda_s&=L(h_s/h_{s+1})^2\in[L/4,L],\\
 \|K'_s\|_{\rm hit}&\le C'_j e^{-c'_j S_{y_{s+1}}^2}.             \tag{2}
 \end{split}
\]
Here $\lambda_s$ is the leading mass transmission in weighted
coordinates, distinct from the normalized tangent of tangent §1.

Indeed the constant and first zeros on a same-type residual
are exact by the projection identity and full inversion in
comparison §1. Each chirality has one alternating two-spin
coordinate and one invariant octet metric. Reflection and reality
identify the two coefficients, also on the complexified
linear conditions. Use orders §2 for two differences on one end
at distance $r\le L$ giving $C_j r^2/L$ with the reverse sum
on the other. Above $L$ use
$L(1+r/L)^{P_s}+L+r\le C_j(1+r)^{P_s}/L$.
This proves the residual gain with precisely the available
moment. On the removed pair the constant returns $L^{-3}$
per child with error $C_j L^{-4}$ by jets (1), including on
the initial raw list. The child count and the new weights
give (2). All other inputs cost less than $g=y_{s+1}^{-1/2}$
after the hit losses. The distinguished estimate of comparison
§2 therefore gives $p_s g$ times the distinguished cost or
a forced seed gain on nonprincipal terms. The first step uses
§1 in place of short zeros. The wave and scalar resets use
orderstep §4 at $h_{s+1}$ before lowering the weight. Their
wave stencil has no same-type reading, and the failed clip
hit costs at most $C'_j(1+b_s)^{C'_j} W_s/t_s$, small by
$W_s/t_s\le2y_s^{-3/8}/S_{y_s}$. This verifies (2) on
the trial disks with the holomorphic dependence required
for the simultaneous map.

Use (2) of comparison with $v_0=0$ and replace $L$ in the
mass update alone by $\lambda_s$. Use unit denominators
$W_l,W_l,W_l/(A_{J_l}L_l),r_l$ on the arrays, mass ($l>0$)
and coupling deviation. The array output on the doubled
domain costs $C_j(1/L+4/A_j)$ plus the small exceptional
estimate. With $i=J_s$ the mass output costs
\[
 \frac{16 A_j}{A_i L_s}+\frac{8 C_j(A_j+1)}L
\]
with the first summand omitted at zero. This follows by
subtracting the transmission in the numerator first and
using $1/\lambda_s\le4/L$. Choose $A_j$ to make $4C_j/A_j$
below $1/256$, then $L(i)$ for both possible next indices
in the first fraction and the other conditions at index $i$.
Each of the three outputs costs at most $1/64$ regardless
of the jump of ratios. The bound on $\Delta_s$ on the same
ball is
$D_s=C_j W_s/t_s^2\le C_j/S_{y_s}+
  C_j2^{-(N-s)}y_s^{1/8}$, increasing $C_j$.
Pay the first summand by $(r_{s+1}-r_s)/256$ and impose
$C_j\le y_s^{1/8}$. Then
$\sum_{s<l}D_s\le (r_l-r_0)/256+2^{-(N-l)}y_l^{1/4}
\le r_l/64$. Cauchy on unit-direction disks, including the
local changes of $\Delta_s$, gives a self-map and contraction
on the unit ball with constant $1/64$ as in comparison §3.

The physical solution with all $v_l=0$ obeys the same map away
from entry by the mod-six rule. With $e_l$ the normalized
differences, $\max_l 2^{N-l}e_l$ is bounded by the larger of
four and $1/32$ times itself. Indeed an adjacent weight costs
at most two and each change in the coupling sum carries
$2^{s+1-l}\le1$. Hence
\[
 e_l\le4\cdot2^{-(N-l)},\qquad
 h_{s+1}^2|\widetilde z_s-z_s|\le C_j W_s 2^{-(N-s)}
\]
by the same derivative estimate on the wave. The heat comparison
has its own $\widetilde\beta_N-6\kappa>0$ and real
$\widetilde v_N/h_N^2$.

## 3. Two fixed observations

At $t$ first remove the extensive scalar separately in each
density. The remaining two kets cost $e^{C_t V_t}$ and their
difference costs $2^{-(N-t)}e^{C'_t V_t}$ by distinguishing
one changed entry of the regular, packing or scalar price
sums as in comparison §4. The divided physical scalar before
normalization is at least $e^{-C_t V_t}$ by common §4.
The heat scalar is nonnegative by paired (2), and exceeds
half the physical one for fixed $t,d$ and large $N$. Thus
the normalized kets differ in supremum by at most
$C_{d,t}2^{-(N-t)}$. Only integrated vacua enter the division.

On both kets use the very same physically constructed measured
start at $t$, including all its numerical subtractions. Its
cost is bounded at fixed $d,t$ by extension §4. For subsequent
common arguments at $l<t$ the noise kernel change in variation
is at most $8\alpha V_l|\widetilde\beta_{l+1}-\beta_{l+1}|$,
and the column norm is $\le2L_{l+1}^{-1/2}$ by uniform
residue counts. At common draws only the wave differs.
Telescope the finite kernels and exterior substitutions to
retain the first error of (1), including with bounded Borel tests.

On the physical side alone compare births $t,N$ at the fixed
observing level $s$. Extension (2) and §§3–4 give differences
bounded by $C_{d,s}\omega_s$ for the arrays and the sum of
remaining scalars above that level. Pending scalar subtractions
below $s$ are a finite sum with the same bound since
$\omega_l\le\omega_s$ there. Separate costs at fixed $d,s$
are bounded independently of $t,N$. Distinguish one changed
factor per partition, using common §4 for the unmarked vacuum.
This gives the second error in (1) in supremum on the held ket,
before subsequent bounded substitutions.

## 4. The positive matrix

Transport the time reflection of paired §1 to each coordinate
axis, with all four AP signs. Each clover carries the product
of its axis signs, each difference its direction sign. For
$k$ centered slots the multiplicative operation on $X$ is
$i C\gamma_4$ per slot in the time frame. The physical label
reflection uses the corresponding spin matrices, conjugation,
and the internal reversal $(-1)^{k(k-1)/2}=i^{k-(k\bmod2)}$.
A monomial written originally in field-order Berezin letters
also requires the conversion $i^{k-(k\bmod2)}$ to a single
exponent coefficient in $X$ units, type by type. This agrees
with $iX$ on a single field and $-X_i X_l$ on two. The
decomposition of descendants preserves the slot count.

Use the signed averages before substitution on the two
branches of every label, including failed masks and the
choice of incident parent. The clover projection commutes
with inversion of the loop in its skew part. The real octet
action, conditional law and common clip transform as in
halves §1, including the conjugated inverse on a reversed
bond. The averaged right inverses of jets §2 intertwine
these symmetries. Uniqueness in jetmaps (2), the chain rule
in (4) there and the two directions in extension (1)
then transport the phase of the whole labelled coefficient.
The central Taylor sites and full order restrictions transform
together. Thus for $H_I$ with sources on the left, $b_I$
odd labels and $RI$ reflected without external reversal,
\[
 \Theta_p H_I=i^{b_I}H_{RI},\quad
 A_I=i^{b_I}(-1)^{b_I(b_I-1)/2}H_I=i^{b_I\bmod2}H_I,\quad
 A_{\Theta I}=i^{b_I\bmod2}\Theta_p A_I .
\]
On disjoint halves the factor $(-1)^{b_I b_J}$ from bringing
the labels to the left gives $A_{I,J}=A_I A_J$. This includes
every within-half contact. No scalar or stencil counterterm
can meet both halves.

At each auxiliary read level $l$ require distance $8 b_l a_l$
from both planes on all endpoints and coefficient arguments.
Include twice the dependence ranges of the instruction laws
in the widths of extension §4. We have
$8L_{l+1}b_l-b_l\ge8 b_{l+1}+2$.
The strict physical supports give this margin for all sufficiently
large $t$ at their measured start. All ratios are odd, so both
planes remain link planes. Conditioning on the finer arguments,
the two enlarged sets use independent draws, while any
intersection inside one set uses identical draws. The pullback
identity of halves (1) follows recursively. The paired Gram
form (2) of paired §2, with both fundamental characters and
the signs above, is therefore positive after the division in
§3 for this retained list. The errors there give (1). For
any finite coefficient vector the quadratic error costs (1)
times the square of its one-norm. Take the upper limit in
$N$ at fixed $t$ and only then let $t\to\infty$. Every
existing entrywise limit is positive semidefinite.
