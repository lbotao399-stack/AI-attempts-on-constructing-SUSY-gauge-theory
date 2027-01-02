# Several original rows at unrestricted positions

OpenAI Codex, 2027-01-01. E07–08. Use
[the repeated-force argument §§2–4](../../research/overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md),
[the expansion §2](../../research/overlap_adjoint_20261205/overlap_breaking_multiple_rows_dec28.md),
[the multiple estimates §§2–5](../../research/overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
and [the local coefficients §§1–3](../../research/overlap_adjoint_20261205/overlap_local_breaking_expansion_dec29.md).
We use [detector (3)](detector.md) and
[sixweights (1),(5)](sixweights.md) for this regulator.
Here the words are centered and the original rows act
by multiplication. A product of transposed equations
would also have hits on the rows themselves.

## 1. A common microscopic density

Keep one copy of $G_\beta$ in finite §1. At any face
with $b$ forces of the extra weight, the factor on
$w>0$ is
\[
                  w^{1-b}\prod_{i=1}^b\mathcal X_i w .
\]
In this formula the $\mathcal X_i$ are the oriented
derivatives for the chosen occurrences, including
transports as in ward. At any order $l$ and for
$0<\delta<1$ the smooth bump has derivative bounded
by $C_{l,\delta} f^{1-\delta}$. On the interior use
the exponential times the inverse $2l$-th power of
$1-240^2(6-2\Re\operatorname{tr}U)$, and outside use
zero. This proves the same bound for $w$ by integrating
against $f$ and applying concavity to the product.
After $k$ further differentiations the displayed
expression has terms with at most $j=b+k$ factors
of differentiated $w$, each term with one more
undifferentiated power than the negative of its
actual count. All such terms cost
$C_{b,k}\sqrt w$ by taking $\delta=1/(2j+2)$.
The extension by zero is smooth. On any coordinate
line leaving the zero set apply the mean value
bound from the last zero up to a positive point.
The next derivative tends to zero there, proving
the assertion successively for every order.
This proof also works for products of higher log
derivatives. Retaining the Wilson weight, the
normalized cost per such face is bounded by
\[
       C_{b,k}w(1)^{-1}
             \exp[-\beta_{\rm bare}(6-2\Re\operatorname{tr}U)/6]
\]
before any further Wilson derivatives. These add
only fixed polynomial powers of the coupling.

For a fixed list of $p$ original labels choose the
incident face of each force first, then group every
choice meeting one face in its single weight.
There are at most $6^p$ choices after splitting
the bounded centered average. On regular faces
use the individual bounds of deletions §3.
On the others retain the intersections and assign
supplying flags before factorization. Distinct
components cannot both use the same face. Apply
the same operation in each copy of the connected
expansion. For each varied overlap kernel use
the two anchored chain sums of deletions §3.
A hit at another specified site costs $C(1+n)$
choices of block for a chain of length $n$, with
the sums bounded on both sides. Slot return in
a trace can only decrease the absolute sum.
The additional covers cost $C(1+n/b_N)$, giving
a summable majorant $C_j(1+n)^{C_j}e^{-cn/4}$
by delay, for $j=J_N$. Take the product of
these sums even for a common hit. The remaining
failed-site cost at $m$ distinct sites is at most
\[
 \left[C_{j,p}(1+y_N)^{C_p}
             \exp(-3S_{y_N}^2/64+288\kappa)\right]^m
\]
by startup §2 and orderstep §2. This includes
the fixed powers of $t_N^{-1}$ after the
displayed raw multipliers are taken out.
Enough reserve remains for the changes of
occupied spaces. This argument uses the fixed
number of insertions even for long stencils.

Use three ordered lists as in columns §2, with
the raw slots on the left and all internal
contractions of supercurrent (1) already made.
The ordered profile estimate is unchanged by
coincidences. Distinguishing one input at the
output root and using the hit estimate just
proved at the other inputs gives
$C_p p_{N-1}^{k-1}\prod_{l=1}^k |G_N(I_l)|$
for the first-step interaction of $k\ge2$
parts as in extension §2. At this step take the
sum of the displayed raw costs for a difference.
Apply the field-order sign once to the whole word.
In particular a product of two centered rows has
no extra raw contact between their $X$'s.

## 2. A linear rule on the labels

Use $F=Z\mathcal E_1$, $A=Z\mathcal E_2$,
$B_i=Z b_i$, $B=\sum B_i$. All currents below
are on the **positive** physical centered derivative
of the corresponding test. Put $q=q_N$,
$R=(p_1-p_2/2)^{-1}$, $\lambda_i=\kappa_2^i/p_2$.
Use both residues $+1,3$ in the superscript
$\perp$ at plus output. Define
\[
 \begin{split}
 S_i&=Z(D_i+b_i^\perp-e_i\mathcal E_2^\perp),\qquad S=\sum_i S_i,\\
 P_i&=-R(\kappa_1^i-\kappa_2^i/2)J_N^\sharp-\lambda_i J_N^\flat.
 \end{split}
\]
With the placements of incurl and detector the
literal identities are
\[
 \begin{split}
 F&=\mathcal B_N(c_N)+G_N,\qquad
 A=q^{-1}(F+J_N-S),\\
 B_i&=P_i+e_i A+S_i,\\
 B&=-J_N^\flat+(R-1)J_N^\sharp
           +(1-q^{-1})(J_N+F)+q^{-1}S .                           \tag{1}
 \end{split}
\]
Indeed $\sum_i P_i=(R-1)J_N^\sharp-J_N^\flat$
and $B=F-A+R J_N^\sharp$ by the definition
of the product-rule subtraction. The first four
$b_i^\perp$ are zero, the last two are
$\mathcal E_1^\perp,-\mathcal E_2^\perp$.
This accounts for the cubic on three negative
letters. Reflect this prescription as a whole.
For every fixed side beyond the onsets, all
coefficients in (1) are bounded. For the seven
differences $S_i,G_N/r$ the singleton arrays
at $s$ are bounded by
\[
            C_{d,\eta}m_s^{1/2+\eta}\omega_s,\qquad
       \omega_s=M_{s,N}^{-1/20},\quad r=y_N^{-1/6+\epsilon}.         \tag{2}
\]
Use incurl §1, supercurrent §4 and detector §3.
Before cancellation at $N$, including $1/r$,
the same bound there follows from the estimates
on the coefficients in detector §2 and the
single bare rows. All summation shifts take
place in the one original argument, keeping
every other coordinate fixed.

## 3. Prescription on all subsets

Expand by (1) by multilinearity. Use independent
current profiles first, of weight $7/2$, before
applying the derivative. Use weight $9/2$ for
the differences and their specified raw shifts.
Use the ordinary physical products without
change on all physical sublists. For a set
$I$ containing a difference, use (2) on a
singleton and extension (1) on any larger
set at $T=N$, with the same reference and
the same $w_I$. Then
\[
 |G_s(I)|+|Q_s|+|z_s|+|v_s|+|W_s(I)|
       \le C_{I,d,\eta} m_s^{w_I-4+\eta}\omega_s .                 \tag{3}
\]
Take just one distinguished difference in
estimating this coefficient. In each partition
the part containing it gives $\omega_{s+1}$,
with loss $\eta/(8p)$ on all parts and the
additional $L^{1/20}$ absorbed in the forcing
budget of extension §2. Use §1 at the first
step. The projected homogeneous multiplier
is at most $C_jL^{-1+\eta/2+1/20}\le1/4$.
In the upward sum use $\omega_l\le\omega_s$
for all $l\le s$. This proves (3) including
the one-step scalar by the same bound with
smaller loss. Use the actual derivative
orders below a reference at its finitely many
steps. The Taylor scalar subtraction of
extension §3 leaves at most
$C\sum_s m_s^{-9/10}\omega_s\le C'm_N^{-1/20}$.
Thus for a completed product containing a
difference, at fixed observation $s,d$ the
full normalized density and the variation
on the attached history cost
$C_{s,d,I}\omega_s$ by jetlimits §1. This
includes pending lower scalars, with (3)
at the fixed lower levels. For the translation
correction of jetlimits §5 every mixed
coefficient of the finite logarithm contains
one mixed sublist. Apply this bound with
$s=0$ to that sublist uniformly on translates
in a slightly larger box. All other sublists
are bounded. Exponentiating the correction
preserves the estimate on the whole output.

Write $[L]_N$ for the result on $L=K\cup I$,
with row labels first in $K$, physical labels
in $I$. Then in full variation at $s,d$,
for any fixed smooth joint test in the
corresponding unit ball,
\[
 \begin{array}{c|cccc}
 \text{row}&F&A&B_i&B\\ \hline
 \text{limiting entry}&0&J(\partial f)&
    -\ell_i J^\flat(\partial f)&-J^\flat(\partial f).
 \end{array}                                                       \tag{4}
\]
In fact $n$ copies of $F$ supply a factor $r^n$
even on their incident counterterms, by (1)–(2).
For all rows $B$, replacement by $-J_N^\flat$
costs $C_{s,d,L}(|R-1|+|1-1/q|+\omega_s)$ by
telescoping (1). For $B_i$ the replacement by
$-\lambda_iJ_N^\flat$ costs
$C_{s,d,L}(|\kappa_1^i-\kappa_2^i/2|+|e_i|+\omega_s)$.
Each replacement of a centered derivative on
the completed terms by an ordinary derivative
costs $C_{s,d,L}a_N^2$, paying three additional
profile derivatives. Use sixweights (5) and
jetlimits §1 for convergence. In particular
the normalized collar contribution tends to
zero. These are estimates after the original
sums over all sites with coefficients $Z,u$
and the single vacuum denominator.

## 4. Restoring literal products

Let $\Lambda_N(H)$ be the bare diagonal
$\sum_o\mathcal D_N^o v_N(H)$ minus the
translation-averaged scalar on $H$ for
$|H|\ge2$, extended by (1). The literal identity
\[
 (\prod_{k\in K}B_k')[I]_N
  =\sum_{\pi}(-1)^{|\pi|}\varepsilon_\pi
    (\prod_{H\in\pi}\Lambda_N(H))[L\setminus\cup\pi]_N              \tag{5}
\]
uses any of the rows $B'_k$ in (1). Sum over
disjoint collections of subsets of size at least
two meeting $K$, including the empty collection.
The sign is the exterior shuffle. Remove the
incident terms from the exponent by multiplying
by their negative exponential. Square-zero
sources leave precisely the stated collections.
Thus the coefficients are spectator independent.
A common point is required with the indicated
profile shifts. This holds on joint tests by
tensor expansion as in whole §3.

In the single physical basis of jets the
coefficient on a field of weight $w$ and
$l$ profile derivatives costs
\[
               C_{d,H,\eta}m_N^{w_H-w-l+\eta},\qquad w+l\le w_H,  \tag{6}
\]
including $w=0$ for numbers in $a_N^4$ mesh
units. Count each external centered derivative
once and take each original row of weight $9/2$.
Indeed factor the upward sum as
$v_N=-\mathcal L_{N,r_H}
\sum_{r_H\le i<N}\mathcal L_{i,r_H}^{-1}z_i$.
The forward map onto total order $\tau=w+l$
has cost $C_\eta m_i^{4-\tau+\eta}$.
Only input orders at least $\tau$ contribute
by jetmaps (4), so its column factors cost
$L^{-\tau}(b_{s+1}/b_s)^{2w_H}$ per step,
besides the four powers from children and
pre-ratio constants with arbitrarily small
power loss on the product. The $b$ factors
telescope. Apply (3) or extension (2) and sum
with smaller loss to give (6). A vector at
$(w,\alpha)$ is the single field on the
diagonal of $\partial^\alpha\Phi$ with the
fixed profile-unit factor there, by the
Leibniz multinomial in jetmaps (4). A change
from $r_H$ to the reference of that field
is a finite triangular change with bounded
inverse on its diagonal, adding only lower
orders. Finally a Taylor scalar at level $s$
has $C m_s^4$ roots per physical volume and
a factor $\rho_s^l$ on its derivatives.
Sum its bound as above, then average over
all microscopic translations to get equal
mesh coefficients. This proves (6). Keep
the allowed charges and inversion signs of
supercurrent §4 on each label, adding them
in the respective cyclic groups. The full
octet tensor space, including equation
columns and the charge-conjugation odd
tensors in products, is used in (5).
Equation (4) controls the completed term.
The remaining literal terms in (5) can have
power divergences.
