# Removing all low readings of a localized product

OpenAI Codex, 2027-01-01. D09. We adapt
[one-root transfer §§2–4](../../research/overlap_adjoint_20261205/overlap_schedule_generation_dec26.md),
[the inverse](../../research/overlap_adjoint_20261205/overlap_diagonal_density_inverse_dec26.md)
and [the coincident arrays](../../research/overlap_adjoint_20261205/overlap_diagonal_density_arrays_dec26.md).
Only the inverse for **one** free polynomial is needed.
We use the full octet jet spaces before quotient by any
equation or total derivative.

## 1. One location

Use the interior levels and symbols $q,P_q,K,\epsilon_q$
of short §1. Write $M=M_{0,q}$. At $q$ put all terms of a
localized insertion supported in a fixed multiple of $a_q$
about $o\in\Lambda_q$ at the root $o$. This is a placement
of the sum, changing its frame when necessary. Each contributing
entry of cover cost $b$ has a descendant at distance $\le C a_q$
from $o$ and hence an old root within $C(1+b)b_q a_q$.
A bounded extension joins $o$ to the support. The cost
$C(1+b)^4 b_q^4$ of summing the old roots is covered by one
spare exponent and $P_q^C$. Below $q$ use just the ancestor
of $o$ on all terms of the group. The joined terms can
take their full share at that parent by columns §1.
No site sum factor remains. Use ordinary placement for
terms meeting other groups.

Fix a parity and top $w\ge5$ in that parity. Write
$V=\bigoplus_{v\le w} V_v$, $P$ for numerical readings
through $w$, $\theta=w+3/4$. Take $r_*$ so that $J_s\ge w+3$
above and at $r_*$. Let
\[
    G_s=T_sG_{s+1}+B_s,\qquad |G_q|\le b,\qquad
           |B_s|\le b M_{s,q}^{-\theta}\quad(s<q)
\]
in the rooted numerical norm with two units of cover.
There is a linear reading $\ell(G)\in V$ of cost $\le P_q^C b$
such that
\[
    \ell(G)=0\quad\Longrightarrow\quad
        |G_s|\le P_q^C b M_{s,q}^{-\theta}\quad(0\le s\le q).       \tag{1}
\]
Use a right inverse $D_q$ from jets §2 simultaneously through
$w$, by triangular inversion. For $r_*\le s<q$ set
$A_s=PT_s D_{s+1}$, $D_s=T_sD_{s+1}A_s^{-1}$. These lifts
remain bounded by pre-ratio constants at their respective
indices. Indeed subtract the compact lift at the child.
The difference with zero readings gains $C_jL^{-w-1}$ by
jets (1), where $L=L_{s+1},j=J_{s+1}$. After multiplying
each column $v$ by $L^v$, the compact term is bounded by
$C_j$ and the reading matrix has diagonal $H_v$, bounded
strictly weight-raising part and errors $C_j(1+K_j)/L$
for a child bound $K_j$. The triangular inverse with
diagonal inverses $\le 2^k$ for $k$ slots costs a pre-ratio
constant. Choose $K_j$ above the compact and two adjacent
resulting lift bounds, then enlarge the ratios for the
error and use the finite product convention of short §1.
In particular $\|A_s^{-1}\|\le L^{w+.01}$.

Write $c_s=PG_s$, $Q_s=G_s-D_sc_s$,
$z_s=P(T_s Q_{s+1}+B_s)$. The complementary recurrence
has multiplier at most $C'_j L^{-w-1}$ and incoming
forcing cost $C'_j b M_{s,q}^{-\theta}$. Since
$C'_jL^{-1/4}\le1/2$ and $C'_j\le P_q^C$,
$|Q_s|+|z_s|\le P_q^C b M_{s,q}^{-\theta}$ for $s<q$
in this range. Set
\[
      \ell(G)=c_q+\sum_{r_*\le i<q}(A_i\cdots A_{q-1})^{-1}z_i .
\]
The terms are bounded by $P_q^C b M_{i,q}^{-.74}$.
If this is zero, solving $c_s=A_s c_{s+1}+z_s$ from
the bottom gives $c_s=-\sum_{r_*\le i<s}(A_i\cdots
A_{s-1})^{-1}z_i$. The same geometric bound gives (1).
The finitely many earlier steps cost a fixed constant.

## 2. A single correcting field

Take a smooth compact $\psi$ of integral one in coordinates
$(x-o)/a_q$, with any fixed displacement of its support.
For $d\in V$ put $G^\psi(d)$ equal to the arrays of the
single field $O^{[q]}(e_q d;\psi^{(q)})$ of wick §§3–4.
Use the actual finite matrices before taking limits.
We show
\[
            \|(\ell G^\psi)^{-1}\|\le P_q^C R^w,\qquad
       e^{Z_q^{7/2}}\le R=M_{q',q}\le e^{2Z_q^{7/2}}              \tag{2}
\]
taking the latest possible $q'$. This is inside $[q-K,q]$,
$P_q^C=o(R^\eta)$ and $R^C=o(M^\eta)$ at any fixed
$\eta>0$.

For clarity here is the one-field test at $q'$. Extract
the flat polynomial on the regular germ, undo Wick order
using (3) of wick, and read on polynomial curvatures
and spinors through $w$ about the ancestor. Denote this
linear map by $\mathcal R$, discarding constants. Its
cost is $\le P_q^C$ by the cover moments and the covariance
bound on axial slots in wick §3. Then for a unipotent
triangular $S$ with both norms $\le P_q^C$,
\[
 \mathcal R G^\psi_{q'}(d)=
       S\operatorname{diag}(R^{-v})\,\mu_\psi(d)+
                  O(R^{-2w})|d|,\qquad
 \mu_\psi(d)_v=\sum_\alpha
      \frac{\int y^\alpha\psi(y)\,dy}{\alpha!}
                             \partial^\alpha d_{v-|\alpha|}.       \tag{3}
\]
Here $\partial$ is the formal total derivative on **linear**
curvatures and spinors. The series is truncated to $V$.
To verify (3), replace the normalized field by the regular
Wick stencil at $T=q+2K$ of wick §3. The error at $q$ is
$\le P_q^C L^{-K/20}$ by wick §4, and below it the single
ancestor map contracts by jets (1). Through $q'$ the actual
stencil differs from the flat polynomial by at most
$P_q^{CK} L^{CK} t_q$ plus the exponentially small tails of
wick (3)–(4). The former change can use that same total
norm above $q$ and the spare output reserve at regrouping.
All these costs multiplied by $P_q^C$ are $o(R^{-2w})$.
By Wick transport of one polynomial the only operation
after undoing the order is the composition of open maps.
In particular a self-contraction is not counted as a
lower Taylor column.

On each open argument the principal alias calculation in
jets §3 carries a homogeneous test of weight $v$ to
$L^{-v}$ times the same polynomial plus lower degrees
with that factor times $C'_j$. The fixed spin and curvature
unit conversions at the reading can be undone first as
in wick §3, at cost $P_q^C$. Express the fields in units
$a_q$ about $o$. A loss of degree $k\ge1$ in a step to
$s+1$ costs $C'_j M_{q',s+1}^{-k}$ after extracting the
scale of the lower degree. Child offsets are bounded in
parent units. The summable losses and the bounded number
of degree drops give the triangular matrix $S$ on the
output coefficient vector with scale on its input. This
is the dual of the map on test polynomials. Its diagonal
is one. In detail, at a given step differentiate the
principal Fourier image in the incoming momentum. The
derivatives on its phase give the polynomial at the
actual fine position. Derivatives on the amplitude
give fixed linear combinations of lower powers at that
position. All nonprincipal aliases have the required
zeros since $J_s>w+2$. Thus these combinations apply
to the whole fine grid and are independent of which
profile is used. Keep the **whole** open transfer through
$T$, using $M_{q',s+1}$ in the drop bound also above
$q$. The resulting $S$ includes those lower powers.
Thus $\mu_\psi$ uses the moments about $o$ on the fine
grid, with ordinary quadrature and stencil error
$O(P_q^C L^{-2K})$ on the fixed polynomial tests. These
errors give the remaining bound of (3). All operations
preserve the invariant space since they act on the
octet arguments equivariantly. The constant moment gives
the identity and all other terms raise weight, so
$\mu_\psi^{-1}$ is bounded.

Let $z=\ell(G^\psi(d))$. Subtract the sequence from
$D_q z$ with zero forcing at all lower levels. Its own
reading is $z$ by construction, its $q'$ norm at most
$P_q^C|z|$. By short (1) and (1) here,
$|G^\psi_{q'}(d)|\le P_q^C(R^{-\theta}|d|+|z|)$.
Apply $S^{-1}\mathcal R$ and only then multiply by
$\operatorname{diag}(R^v)$. Equation (3) bounds $|d|$
by $P_q^C(R^w|z|+(R^{-3/4}+R^{-w})|d|)$. Absorb the
last terms. Equal finite dimensions prove (2).
Thus for any input of §1 one can subtract such a single
field with $|d|\le C_\eta M^\eta b$ and obtain (1) with
$C_\eta M^\eta$ in place of $P_q^C$. The forcing has to
stay unchanged.

## 3. Inhomogeneous coefficients of an entire list

Take $n\ge2$ labels of top weights $\Delta_i$ including
profile derivatives on compact rescaled tests with uniform
fixed smooth bounds. They can coincide. In the actual
exponent of extension before jetlimits (5) scale each
source by $M^{4-\Delta_i}$. Put
\[
 w_I=4+\sum_{i\in I}(\Delta_i-4),\qquad b_*=\max(5,\lceil
 w_{\mathbf n}\rceil),\quad \mathbf n=\{1,\ldots,n\}.
\]
Take $v_I=b_*$ on even subsets, $b_*+1/2$ on odd ones,
$\theta_I=v_I+3/4$. For each nonempty subset choose an
integral-one shape in a separate closed ball outside the
common rescaled support ball, all mutually separated.
Subtract in the exponent a single field of §2 with that
shape, top $v_I$, vector $d_I$ and ordered source $\eta_I$.
Use the source sign before the physical conversion.
Every product involving a repeated variable vanishes.
We can choose the vectors so the nonscalar arrays satisfy
at any fixed $\eta>0$
\[
 \begin{split}
 |d_I|&\le C_\eta M^\eta,\\
 |G_s(I)|&\le C_\eta M^\eta
  \begin{cases}
        M_{q,s}^{B|I|},&s\ge q,\\
        M_{s,q}^{-\theta_I},&s\le q
  \end{cases}                                                     \tag{4}
 \end{split}
\]
for a fixed $B$. The finite coefficients do not depend on
external spectators.

Indeed each original occurrence of actual weight $w$
has prefactor at most $C M^{4-w}$ after evaluating its
profile derivatives. Its remaining scaled tests cost at
most $P_q^C$ in jetmaps §1 since
$\rho_s/a_q=b_s^2/M_{q,s}$ for $s\ge q$. Extension (2)
gives the upper range on an original sublist by cancellation
of $\prod M^{4-w}$ against $M_{0,s}^{\sum(w-4)}$,
spending an arbitrarily small power of $M$ for its loss.
For a column with derivative positions already included
in its top, apply extension (2) at that assigned top
with the divided profile tests. The bound for each such
test on this range is $C\max(1,\rho_s/a_q)^{D+1}$
in the ordered norm, including the derivatives already
inside the column. This gives the same cancellation
without changing the prescribed subtraction. For a
correcting field alone use short (1) directly. For a
mixture expand on the disjoint sets of correcting variables.
Treat all remaining originals as one group. No starting
joint subtraction between groups survives. From $q+K_0$
up the proof of short (1) suppresses every such joined
entry by the traversal exponential. Here choose $K_0$
large enough to pay $P_q^C$ and powers of $M_{q,s}$.
A possible factor $M^\eta$ is kept **outside** this
estimate, distributing its budget among the finitely many
parts. Below that level through $q$ the $O(Z_q)$ steps
cost $P_q^C$ and at most $n-1$ genuine joins. This proves
the upper range with $B$ larger than all individual power
bounds. The regrouping cost of §1 is allowed at $q$.

Induct on the set size, omitting $d_I$ until every proper
subset is treated. Below $q$ use the exact downward equation
of extension (1). Every forcing is a sum over proper parts
with product cost from extension §2. For two or more
parts the sum of their $\theta$ exceeds $\theta_I$ by
at least $b_*+1/4$. Thus the forcing costs
$C_\xi M^\xi M_{s,q}^{-\theta_I}$ for every $\xi>0$
by (4) on the parts, allowing $P_q^C L_{s+1}^{\theta_I}$
in that loss. Inserting $d_I$ changes only the linear
input on this set. Apply (2) and (1) with $w=v_I$,
spending the remaining loss at this step. This proves
(4). Original scalar contacts retain their original tests,
placements and Taylor centers. There has been no claim
that the remaining numerical coefficients are small.
