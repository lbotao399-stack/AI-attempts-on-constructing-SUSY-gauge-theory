# Products of the original rows on the fitted trajectory

## One measure at a repeated face

Use $m=0$ and the [six microscopic terms](microscopic.md)
in each simple ideal, with all internal contacts already
made in centered order. Take any fixed list, including
repetitions and both spin projections. On their common
support we first justify multiplication against the
original density. A product of variations acting on
later rows has additional hits and will be distinguished
from this operation.

Take the convolution $w$ on this copy in [the plaquette law](finite.md).
At a face hit $b>0$ times by collar forces its one factor,
on $w>0$, is
$$
       w^{1-b}\prod_{i=1}^b\mathcal X_i w .                         \tag{1}
$$
Use the actual direction at each occurrence. For any
fixed differential order $k$ and $0<\delta<1$, derivatives
of the bump $f$ through that order cost $C_{k,\delta}f^{1-\delta}$.
Indeed on the positive side differentiation introduces
at most $2k$ powers of the inverse distance in the exponent,
absorbed by $f^\delta$. The same bound for $w$ follows
by integrating $f(v)f(u^{-1}v)^{1-\delta}$ against probability
Haar and applying concavity, since $0\le f\le1$.
After $k$ more derivatives of (1) there are at most $b+k$
differentiated factors, and with $j$ of them the undifferentiated
power is $1-j$. Take $\delta=1/(2(b+k+1))$. Every term is
bounded by $C_{b,k}\sqrt w$, including derivatives of transports.
The zero extension is smooth. Along a coordinate segment from
a zero to a point of positivity, apply the difference bound
from the last zero on that segment to each extended derivative
successively. Its next positive-side derivative tends uniformly
to zero at the initial zero. This proves the claim by induction.
The proof also covers products of higher derivatives of $\log w$
against one $w$, by the same count of denominators.

After removal of the constant per plaquette the bound with
the bare Wilson factor is therefore
$$
       \frac{C_{b,k}}{w(1)}
       \exp\!\left[-\frac{\beta_{\rm bare}}{2l}
                         \|1-L(u)\|_{\rm HS}^2\right].
$$
Further Wilson derivatives cost fixed polynomial powers of
$1+\beta_{\rm bare}$. In particular this argument does not
set $w(1)$ equal to one. At a relift use the unique chart of
the positive factor and its zero extension. For different
blocks differentiate their own factors before multiplying.

Split each direction into its two ends and each force into
at most six incident plaquettes. Group the choices by face
before splitting into connected supports. A common face belongs
to only one such support, in each copy of the logarithm expansion.
On protected faces use [the regular force bound](deletions.md).
On failed ones retain the supplying flags and the complete
negative as well as positive tests. For $p$ labels and $k$
distinct supplying sites the [initial flag price](step.md)
is bounded, after the displayed raw multipliers are removed, by
$$
 \left[C_{j,p}(1+y)^{C_p}
          \exp(-3S_y^2/64+96l\kappa)\right]^k,
          \qquad j=J_N,\quad y=x_N .
$$
Indeed at most 24 faces meet a site, with the same shifted
price on the unvaried faces. The derivatives on (1) use only
the fixed orders on failed values at startup, with positive
derivatives in the regular estimates on protected arguments.
Enlarge the surviving constants for the fixed number of
insertions. The change of occupied subspace retains its
reserve in the seeded bound of the step.

For a chain of $n$ blocks in a varied kernel, an additional
specified hit has at most $C(1+n)$ possible blocks. Anchor
at that block and sum in both directions with the row and
column bounds of [the two equations](deletions.md). A return
in a trace only restricts the sum. The moment and cover
costs, including $C(1+n/b_N)$ cover units, leave a majorant
$C_j(1+n)^{C_j}e^{-cn/4}$ for each chain after delay.
Use the product majorant even for repeated hit locations.
These estimates apply before summing smooth joint tests.
Thus the first connected step on $k\ge2$ prescribed parts
has the bound $C_p p_{N-1}^{k-1}$ times their separate raw
costs as in [the connected estimate](collisions.md). For
a difference these costs are initially added. One uses the
original ordered lists in [the source placement](marks.md).
Two centered labels have no additional raw contraction with
each other. To request the literal uncentered word, insert
all the inter-label $C^{-1}$ contractions of [the ket](frame.md)
with the left ordering sign before applying this rule. A
contraction is a delta of its two specified sites, also for
specified slots internal to a chain. Its chain sum is bounded
by the same two-sided argument. This preserves the original
choice of which terms are internal to (1) of the microscopic
proof.

## One linear prescription

Write $F=Z\mathcal E_1,\ A=Z\mathcal E_2,\ B_i=Z b_i$,
$B$ for the sum of the six $B_i$, $S_i=ZD_i$ and $S=Z D_*$
in this calculation. The $D_i$ in (6) of [the projection](microscopic.md)
already include all other charges. Take all currents below on
the **positive** centered physical derivative of the profile.
For $R=(p_1-p_2/2)^{-1}$, $\lambda_i=\kappa^i_2/p_2$ the
identities are
$$
\begin{aligned}
 F&=\mathcal B_N(c_N)+G_N,&
 A&=q^{-1}(F+J_N-S),\\
 B_i&=-R(\kappa^i_1-\kappa^i_2/2)J_N^\sharp
                  -\lambda_iJ_N^\flat+e_i A+S_i,\\
 B&=F-A+R J_N^\sharp\\
  &=-J_N^\flat+(R-1)J_N^\sharp+
              (1-q^{-1})(J_N+F)+q^{-1}S .                         \tag{2}
\end{aligned}
$$
Indeed $Z[S]=R J_N^\sharp$ and
$Z([T]+[S]/2)=J_N^\flat/p_2$ by [the trace identity](bare_limits.md).
The sums of $e_i,\kappa^i$ are $q-1,p-(1,0)$. This checks
both the total and the correction signs. The reflected
prescription uses the reflection of the whole identity.
On the selected tails $q\to1,\ R\to1$ and $\lambda_i\to\ell_i$
by [the six limits](trace_weights.md). No inversion of a
vanishing limiting trace amplitude has been used.

For $r=y^{-1/6+\epsilon}$ in [the open-state estimate](detector.md),
the singleton estimates for $G_N/r$ and the six $S_i$ at
any $s$ are
$$
          C_{D_0,\eta}H_s^{1/2+\eta}\omega_s,\qquad
          \omega_s=M_{s,N}^{-1/20}.                               \tag{3}
$$
The same bound at $s=N$ applies to the separate costs
before cancellation since $1/r$ costs an arbitrarily
small power there. The profiles shifted in (2) always
use their own original variable. Thus (2) is a prescription
on individual labels, including any labeled sublist.

## Descent on every incident set

Expand (2) before forming products. Use the physical
products on all sublists of physical fields exactly as
in [the joint distribution](source_limit.md). Before the
external derivative use weight $7/2$ for a current, and
use $9/2$ for the differences with their rooted shifts.
On a set $I$ with a difference use the same references,
$w_I$ and recursion as in [the collision construction](collisions.md),
with (3) on singletons. Keep [the central leg tests](mixed_jets.md)
including the simple unit. Then
$$
 |G_s(I)|+|Q_s(I)|+|z_s(I)|+|v_s(I)|+|W_s(I)|
       \le C_{I,D_0,\eta} H_s^{w_I-4+\eta}\omega_s                 \tag{4}
$$
for the defined terms. Here $G_s(I)$ is the connected array.

Distinguish one difference. At a join one part contains
it, paying $\omega_{s+1}$ while the other parts use
their ordinary bounds. Take loss $\eta/(8|I|)$ on each.
The extra $L_{s+1}^{1/20}$ fits the delayed polynomial
budget at that step. The initial product uses the common
density estimate above. On the projected remainder the
multiplier after division by the units in (4) with
half the loss is bounded by
$C_j L_{s+1}^{-1+\eta/2+1/20}\le1/4$. In the ascending
solve $\omega_l\le\omega_s$ for $l\le s$. This proves
(4), also for the single-step emission. The winding
estimate of [the equation calculation](equations.md)
is applied to each combined difference. A scalar with
no central legs after subtraction through $w_I$ leaves
$$
 C\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
         H_s^{-9/10}\omega_s\le C' H_N^{-1/20}.
$$
At a fixed observation level and period, the full density
and its variation on the attached history cost $C_{s,D_0,I}\omega_s$.
Below a reference there are only the fixed lower steps.
The central smoothing error
$C a_N^{1/4}(1+H_t)^C$ and omitted sectors with their
central coupling factor fit this bound. Each mixed
coefficient in [the translation change](translations.md)
has a sublist with the difference, also on the larger
box of translated profiles. Exponentiating preserves
the estimate. This proves it for the unmodified common
scalar prescription.

Consequently on completed lists, with all joint test sums
and one original vacuum divisor, the replacements in the
cutoff limit are
$$
 \begin{array}{c|cccc}
 \text{label}&F&A&B_i&B\\ \hline
 \text{entry}&0&J^0(\partial f)&-\ell_i(J^0)^\flat(\partial f)
                            &-(J^0)^\flat(\partial f).
 \end{array}                                                       \tag{5}
$$
Orient the row as in [the microscopic projection](microscopic.md)
and use the corresponding fixed-side limits before the
second selection. All physical current rows acquire the
same factor $\sqrt{2/c}$ there. In fact $n$ copies of $F$
supply $r^n$ by multilinearity using (2) and (4). Replacing
$B_i$ by $-\lambda_i J_N^\flat$ costs
$C(|\kappa^i_1-\kappa^i_2/2|+|e_i|+\omega_s)$, and replacing
$B$ by $-J_N^\flat$ costs $C(|R-1|+|1-1/q|+\omega_s)$.
For each centered derivative, passing to the smooth
derivative costs $C a_N^2$ in three more derivatives.
Telescope for any finite number of replacements. This
controls the full breaking including its finite trace.

## Inversion on the original product

Let $[L]_N$ denote the completion just specified, and
$\Lambda_N(H)$ the starting diagonal term in its exponent
on $H$, including the negative averaged number. For $L$
the disjoint union of the original rows $K$ and the physical
positions $I$, the following identity uses any choices of
the rows $B'_k$ in (2) in their original order,
$$
 \left(\prod_{k\in K} B'_k\right)[I]_N
  =\sum_{\substack{\pi\\\mathrm{disjoint\ incident\ sets}}}
     (-1)^{|\pi|}\varepsilon_\pi
        \left(\prod_{H\in\pi}\Lambda_N(H)\right)
                       [L\setminus\cup\pi]_N .                    \tag{6}
$$
The collections include the empty one. Each set has
size at least two and meets $K$. Multiply the even
source exponential by the negative exponential of
these terms. Distinct occurrences have independent
square-zero sources. Hence every collection occurs
once, with just the sign $\varepsilon_\pi$ of putting
the ordered letters back. On a joint test the formula
follows by Fourier extension as in [the source bound](source_limit.md).
A common point is used with the indicated original
shifts, on every contact including numerical ones.

The cost in the physical basis at field weight $w$ and
total test order $k$ is
$$
 C_{\eta,D_0,H}H_N^{w_H-w-k+\eta},\qquad w+k\le w_H .               \tag{7}
$$
Indeed before external derivatives the new coordinate
is $-\mathcal L_{N,r_H}$ applied to the sum of
$\mathcal L_{i,r_H}^{-1}z_i$ over $r_H\le i<N$.
At output order $\tau=w+k$ each contributing input
has order at least $\tau$ by [the triangular map](columns.md).
The factored forward cost is
$C_\eta H_i^{4-\tau+\eta}$, since the additional powers
of $b_{s+1}/b_s$ telescope along each path with
nonincreasing remaining derivative budget, or are
bounded by the product with exponent $2\lceil w_H\rceil$.
All fixed multiplicities fit the arbitrarily small
loss. Sum against (4) with a smaller loss. The diagonal
Leibniz rule identifies that vector with the single-field
lift at the indicated order. Changing its reference uses
only fixed triangular changes. Count each external derivative
once. For $w=0$ use the number estimate per volume of
[the incident identity](reduction.md), including measures
within a translated cell. This gives (7). It bounds the
coefficients of the original product independently of
its spectators. They need not have finite limits separately.
The argument extends [the octet repetition rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/multiple.md)
to the merged axial charges, the simultaneous simple
columns and the open central arguments.
