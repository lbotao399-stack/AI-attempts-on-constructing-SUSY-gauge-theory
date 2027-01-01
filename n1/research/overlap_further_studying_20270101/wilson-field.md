# The Wilson derivative as a calibrated mass insertion in the local field algebra

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use both integrations on one bare law,
the original AP denominator and the field hypotheses of
[Force split](force-split.md), [Contact field](contact-field.md)
and [Multiple products](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md).
All estimates below concern fixed finite lists. In particular this
is conditional on their analytic inputs. No vacuum condensate or
threshold bound is used to calibrate the insertion.

## 1. The local polynomial and two probes

Use $V=gQ$, the ordered spin pair, $J^{u,v}$ of
[Centered row §1](centered-row.md) with bounded frozen coefficients,
and the actual exponential coefficient
$\mathsf b=\beta_N-2\kappa$ of
[Trajectory (3)](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md).
Define
\[
 \begin{split}
 A_{yj}&=(v_{2,y;j}J^{u,v}_{1,y}-v_{1,y;j}J^{u,v}_{2,y})/(6g^2),\\
 B_y&=\frac{\mathsf b}{2}\sum_j A_{yj}\sum_{p\ni j}X_j\operatorname{Tr}U_p,
 \qquad B(f)=z\sum_y f(ay)B_y,\qquad z=\sqrt3 a/\mathsf b .
 \end{split}                                                       \tag{1}
\]
Here the indexed $v$ is the link velocity, $v$ without indices
is the current coefficient. Include both endpoint incidences.
The two negative letters of $A$ are at distinct sites, so (1)
is also its centered representative. Write $S_\pm(f)$ for the
bare centered masses in these same units, and
$L(f)=z\sum_y f(ay)L_y$ for the contact of
[Index contact (1)](index-contact.md). Use $(u,v)=(1,0)$
unless displaying the more general dependence.

**Result.** In a separated product with arbitrary physical
polynomial fields one can replace (1) by $(u-v)S_-(f)$ up to
a term tending to zero at fixed sufficiently large selected
period. This works simultaneously on any fixed number of such
positions including reflected ones. Section 3 gives the local
choice of incident terms when positions meet. Thus the
Wilson derivative in this ordered measurement has a field
normalization even when its vacuum reading with a second
negative mass is zero.

First take just one mass spectator $S_\sigma(h)$ of either
chirality, with separated smooth tests. We claim
\[
   \omega\big((B(f)-(u-v)L(f))\,S_\sigma(h)\big)=O_{d,f,h}(t_N)
                                                                    \tag{2}
\]
where $d$ is the period and $t_N$ is in fixed-ratio units.
The signed integer is $\nu=-2+2\sigma$, taking $\sigma=\pm1$.
The Ward integration by parts of
[Integrated contact (4)](integrated-contact.md) applies with
this spectator, whose **centered** version is link independent.
Only planes containing the displaced direction meet the
variation, hence the contact is exactly $(u-v)L$ by
Centered row §2. The other two density terms have the same
spatial coefficients as Force split with $J^{u,v}$.

For the collar there is no deletion. For the differentiated
overlap first undo centering on the entire product as in
[Signed charge (1)](signed-charge.md). With $P_j=\lambda^T
C(X_jD)\lambda/2$ and the contraction map $T$ there, the
part without a crossed deletion is the centered insertion
\[
    \operatorname{pr}_{-2}\, T^{-1}(A_{yj}P_j)
\]
beside the untouched centered spectator. In fact the latter
already has integer charge $2\sigma$. Inside the first factor
only the mixed part of $P_j$ with no deletion and the two
equal-sign parts with one deletion of that sign contribute.
Thus the single marked estimate of Force split §3 applies
unchanged, including on index zero. At a separated pair
there is no need for a harmonic weight. On a support meeting
both tests split $1$ as $\sum_{i=1}^2(r_i(x)-r_i(y))^2/2$
where $r_1,r_2$ are smooth, with vector values $(1,0)$ on
the first support and $(0,1)$ on the second. Equivalently
use the gain from a support reaching both tests. The slope
estimate of that section gives the same summable pair bound.
After restoring $t_N$, these terms cost $O_d(t_N)$.

For every crossed deletion the contraction is onsite. A
spectator letter must meet an endpoint of $X_jD$, since
the two letters of $A$ are within one mesh of the first
support. The intervening distance is at least $\Delta/a$
for fixed $\Delta>0$. Hence the coefficient vector after
deletions is bounded by $C a^{-C}e^{-c\Delta/a}$ by
Centered row §3. There are at most four letters left.
Apply [Mass minors (3)–(4)](mass-minors.md) with the AP
normalized gauge weight, before integrating the Pfaffian.
Only degrees zero and two of the full mass polynomial
are needed on this even parity. The constant degree integrates
to one. For degree two the bound of Local contact §2 applies
also to the sum of centered masses of both signs. Indeed the
same raw recursion on the two labels has rooted linear costs
$p_s a_s/x_s$ and double costs $p_s(a_s/x_s)^2$, with either
choice of signs, by [Marginal mass (5)–(6)](marginal-mass.md).
The scalar sum now costs $O_d(1+a^{-2})$ using every root.
Divide by $z^2$ to restore the unscaled polynomial coefficient,
with its factor $1/2!$. This is polynomial growth. Extra zero
modes do not change this argument. This proves (2).

## 2. Removing the two mass readings

Here is a useful general form of the estimate. Use the
increasing schedule and put $M_l=a_0/a_l$, $M_{l,N}=M_N/M_l$.
Let $H$ be any translation covariant even gauge singlet of
charge two modulo four in centered variables, with the
profile at its root. Take a fixed finite stencil with the
raw estimates of [Columns §2](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
at cost $M_N^{-1+o(1)}$ per root, including its calibration,
and the corresponding several-label estimates at startup.
For (1) these conditions follow directly. On regular arguments
the clover and the trace derivative are smooth local
coefficients with the fixed paths to the root. The two raw
slots cost at most the fixed power $h_N^2$, and
$z\mathsf b=\sqrt3 a$. The finite shifts, scaled derivatives,
cover and $h_N$ costs are $M_N^{o(1)}$ by the schedule delays.
On failed arguments use the value estimate with the incident
flag. For joint insertions use
[Multiple start §4](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md),
retaining all incidences. This also applies to $zL_y$.
No uniform smallness of $B_y$ as a function of the links is needed.

There is a numerical vector $c_N(H)$, independent of the other
positions, such that with $S=(S_-,S_+)$
\[
                  H=S c_N(H)+R_N(H) .                              \tag{3}
\]
This is a decomposition of the actual fine stencils. For every
$0<\alpha<1$ the residual has the following rooted bound on
all eligible scales, for arbitrarily small $\epsilon>0$,
\[
              \|R_l\|\le C_{\alpha,\epsilon,d}
                        M_l^{-1+\epsilon}M_{l,N}^{-\alpha}.         \tag{4}
\]
No limit or bound on $c_N$ is needed for (4).

Indeed first transport the singleton down to the common charged
reference $r$. At each scale split off the constant reading
against the two mass columns. Denote the transported array by
$D_l p_l+E_l$, with $\mathcal P E_l=0$ through three. There
is no lower field or number by charge. These readings are
constant over roots by the translated parent tree of Columns
(4). With $L=L_{l+1}$, $j=J_{l+1}$, put
$U_l=L^4 M_l^{(3;3,0)}$ in the matrix notation of Columns
(the superscript distinguishes a matrix from the scale).
Then
\[
 \begin{split}
   p_l&=U_l p_{l+1}+e_l,\qquad
   \|E_l\|+|e_l|\le C_j\|E_{l+1}\|,\\
   \|U_l^{-1}\|&\le C_j/L .
 \end{split}                                                       \tag{5}
\]
Use Columns (3) through weight three, which gives $C_j L^{-4}$
per child before summing. The subtraction and its reading
fit in the same estimate by the spare cover. Equation (5)
also holds at the raw step with its raw cost. The product
$U_r\cdots U_{N-1}$ is invertible. Choose the unique two
bare mass coefficients giving the same $p_r$ as $H$.
This is possible in the stated units by [Mass ratio (1)](mass-ratio.md).
Subtracting this column leaves all $E_l,e_l$ unchanged
and replaces $p_l$ by $b_l$ with $b_r=0$.

To check the exponents, bound $E_l$ first with
$M_l^{-1+\epsilon}M_{l,N}^{-\alpha}$. The multiplier is
$C_j L^{-1+\epsilon+\alpha}$, eventually at most $1/2$
for $\epsilon<1-\alpha$ by the choices of Columns. At the
top the bound holds with arbitrarily small loss. This
bounds $e_l$ as well. Solve $b_{l+1}=U_l^{-1}(b_l-e_l)$
upwards. The multiplier in the same units is
$C_j L^{-\epsilon-\alpha}$, also eventually at most $1/2$.
The finitely many earlier steps change only a constant.
Absorb the column norm $K(J_l)$ by first using a smaller
loss. This proves (4) including the part of the original
stencil in the two mass directions. In particular the
coefficient at the bare end need not be predicted from
the value of that stencil at identity links.

## 3. Products and the calibration of (1)

Assign three to each residual in (3). Use the recursion
[Multiple products (2)–(3)](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
on every mixed sublist of size at least two, leaving
the physical sublists unchanged. For a mixed list $I$
the subtraction solves for the reading through
$w_I=4+\sum_{i\in I}(\Delta_i-4)$, with zero reference
coefficient. Its initial diagonal addition is the upward
solution at $N$ in the bare columns. Use the local scalar
Taylor subtraction at the same degree with its translation
correction. Omit a negative order. These choices specify
all incident terms by multilinearity, expanding (3)
before doing the recursion. The two mass parts use the
original physical prescription. In a separated experiment
these additional incident terms vanish.

For a word with a residual, distinguish one such position
and put the factor $M_{l,N}^{-\alpha}$ on every subset
containing it. At a nonlinear step exactly one part
carries the factor. The sum of the powers $\Delta_i-4$
on a partition gives $w_I-4$, also for a mass residual.
The linear recursion after removing the reading costs at
most $C_j L^{-1+\alpha+\epsilon}$ in those units, since
the next dimension of the same parity is one higher,
and the upward inverse sees a nondecreasing gain factor.
The detailed summation is [Mixed rate §1](mixed-rate.md)
with (4) as singleton estimate. For $w_I$ below the
first field the estimate only improves. The scalar on
an even list costs $C M_l^{-1+\epsilon}M_{l,N}^{-\alpha}$
after Taylor removal and summing the roots, with odd lists
zero. Thus taking $\epsilon<1-\alpha$ gives
$O_{\alpha,d}(M_N^{-\alpha})$ at any fixed observation level,
including the integrated answer. The mixed diagonal
recursion works for any fixed list with these degrees by
the same coverage and initial bound as Multiple products
§§2–4. The gain applies before any mass coefficients
from other positions have been restored.

It remains to bound and determine those coefficients. Fix
one pair of separated reflected tests as in
[Matching (3)–(6)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
The two probes in (2) are the two rows of an invertible
mass matrix on $S$. Reflection exchanges the two signs.
The common finite conversion and its inverse are bounded
on the selected tail by Mass ratio and
[Bare calibration (2)](bare-calibration.md), using both
directions of Witness (2) on the fixed schedule. Hence
the Gram lower bound gives a bounded inverse at every
sufficiently large selected period and all sufficiently
fine cutoffs there. For $L$ the two readings agree with
$S_-$ up to $o_d(1)$ by Contact field (1). Solve the
two systems using (3)–(4), first for $L$, then using (2)
for $B$. With $e_-=(1,0)^T$,
\[
 \boxed{\quad c_N(L)=e_-+o_d(1),\qquad
   c_N(B)-(u-v)c_N(L)=O_d(t_N)+O_{\alpha,d}(M_N^{-\alpha}) .\quad}   \tag{6}
\]
The scales on the two terms refer to the two integrations
at the same cutoff. The second comparison uses the measured
contact column. No rate for the first equality is needed.

In a multiple product expand (3) at every occurrence. By
(6) coefficients are bounded. Every term with a residual
tends to zero by the preceding estimate. The other terms
use only physical products and have the claimed replacement
up to $o_d(1)$, which proves §1. A reflected occurrence
uses the reflected operation throughout. The statement
persists in the ordered limits for coefficients with
limits. For example the relative weights
$(\hat u_1,\hat u_2)/k_1$ of Centered row (2) give unit
coefficient. This fixes a local representative of the
mass field. It does not identify the symmetric physical
anticommutator with (1), fix the scalar contact of an
unsubtracted pair, or prove a nonzero chiral square.

[Checks](test_np_wilson_field.py) use ordered nonsymmetric
matrices to test both inverse recursions, a zero diagonal
in the two-probe system, and all powers for the mixed steps.
