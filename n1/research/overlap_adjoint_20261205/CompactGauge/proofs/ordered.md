# Higher ordered action derivatives and a stress mark

## Singular ordered action term on a simple ideal

Use the original mass, sea, norm, paths and two corrected equations
of [poles.md](poles.md), before any action-derivative contacts.
Write $S$ for the action, $S_\mu$ for the current.
Take any unit $v$ and profiles
$\xi^TC=\chi v^*$, $\zeta^TC=\chi(\mathcal Jv)^*$.
Let $w_i=2\sin(t_i/2)$, $c_i=\cos(t_i/2)$,
$s_i=\sin t_i$, $d\mu=d^4t/(2\pi)^4$ on $[-\pi,\pi]^4$ and

$$
 h_m(t)=\frac{1-m}{2\sqrt{1+2\sum_{\substack{i<j\\\mathrm{axes}}}
                         (1-\cos t_i)(1-\cos t_j)}},\qquad
 A_\mu=\int c_\mu^2\sum_{\substack{\rho\ne\mu\\\mathrm{axes}}}
               (w_\rho^2-2h_m s_\rho^2)\,d\mu .
$$

Then the actual ordered term obeys

$$
 \begin{aligned}
 a^2\langle E_u E_{\mathcal Ju}\,q_\zeta q_\xi S\rangle
 &=\int f^2\sum_{\substack{\mu\\\mathrm{axes}}}A_\mu
       (|v^*\gamma_\mu u|^2+|v^*\gamma_\mu\mathcal Ju|^2)+o(1),\\
 &\hspace{20mm}9/4+3m/4\le A_\mu\le3 .
 \end{aligned}
$$

Interchanging $\xi,\zeta$ negates the leading term. For
$v=\gamma_4 u$ the fourth square sum equals one.

To compute it use the last three terms of [the complete
breaking](breakings.md) multiplied by $\xi^TC/(g_0\sqrt a)$,
which give the first action derivative before summation by parts.
Vary every factor with $q_\zeta$. Two corrected equations kill
terms without slots and hit both slots of a quadratic. A four-slot
term from link variation of the cubic leaves two slots contracted
at cost $1/m$. The diagnostic site power is $a^2 a^3/a=a^4$.
The four-slot coefficients cost $C g_0^2/m$ after summation by the
marked kernel estimate including the differentiated incoming
rotation and second link derivative. Varying $D_m$ in the linear
term or a gluino inside the cubic leaves a clover costing $O(g_0)$
in mean absolute value, with the remaining coefficients summable.
The convolution Hessian carries $g_0^2$ and has bounded moments.

The remaining terms are the Wilson force derivative and the
clover derivative times $D_m$. Keep a fixed sign degree $l$
initially. The omitted absolute row sum is bounded by
$C\sum_{\substack{j\ge l\\\mathrm{series}}}
(1+j)^4(97/98)^j$. Discard cell boundary strips of width
$10P+10l+20$ at cost $O_l(a(P+1))$. At different hit positions
a private final run exists by [the placement test](endpoints.md).
At identical positions both colors are the same transported unit
vector. The finite tree frame tends to identity in first moment,
and the flat tensor is color diagonal. Move the profiles to the
anchor at $O_l(a)$ cost. Identical-site selection is the Fourier
integral of the two symbols at $t,-t$. Then remove the sign tail.

In midpoint coordinates the tangent divided by $g_0$ is
$c_\mu l_\mu$, $l_\mu=\zeta^TC\gamma_\mu\lambda$. The second
variation of a squared chord at one is the Lie metric. The flat
curl symbol has entries $i w_\rho$. Thus the two terms give

$$
 \begin{aligned}
 -Q_\zeta E_\mu/g_0\big|_{\rm Wilson}
 &= c_\mu\sum_{\substack{\nu\\\mathrm{axes}}}
       (\delta_{\mu\nu}|w|^2-w_\mu w_\nu)c_\nu l_\nu,\\
 Q_\zeta F_{\rho\mu}/g_0
 &=i(s_\rho c_\mu^2 l_\mu-s_\mu c_\rho^2 l_\rho).
 \end{aligned}
$$

Individual axis inversions remove the off-diagonal force terms,
scalar part of the other Dirac symbol and unequal sine products.
Its odd part is $-ih_m\sum_{\substack{\rho\\\mathrm{axes}}}
\gamma_\rho s_\rho$ at $-t$. Using
$\gamma^{\rho\mu}\gamma_\rho=-\gamma_\mu$ gives precisely the
integrand of $A_\mu$ in order
$(\zeta^TC\gamma_\mu\lambda)(\xi^TC\gamma_\mu\lambda)$.
The hits give minus the determinant of the two rows evaluated on
$u,\mathcal Ju$. Commutation with $\mathcal J$ and $\mathcal J^2=-1$
give the positive square sum. The means of $c_i^2,w_i^2,s_i^2$ are
$1/2,2,1/2$ respectively and $0\le2h_m\le1-m$, giving the bounds.

## A different pole on the center

On one cell choose a real compact bump $f$. Use equation tests
$E_u,E_w$ with the same transported central unit direction,
$u=e_2$, $w=e_4$ in the four-spinor basis. On a neighborhood
of the support take $\xi=e_1$, $\zeta=X_4 e_1$ with smooth
cutoffs. Both orders use the same test. Then

$$
 \frac a m \langle E_u E_w q_\zeta q_\xi S\rangle
 \longrightarrow \int f^2,\qquad
 \frac a m \langle E_u E_w q_\xi q_\zeta S\rangle
 \longrightarrow -\int f^2 .
$$

The central spin matrix is link-independent, the cubic absent.
Here the two equation colors are parallel at **all** sites of the
cell in component frames. The two hits of the gauge Hessian give
a lattice curl of a smooth endpoint average on each tangent,
so after multiplication by $a^2$ the cost is $O(a^2)$ including
the collar, by [the angular Hessian estimate](neutral.md).
For the clover derivative the projected angular derivative equals
identity plus $O(g_T^2)$ in mean uniformly after the harmonic sum.
On a smooth hit vector $f u$ the linearized angular curl therefore
gives, per plane $\rho\mu$, after division by $g_T$,

$$
 a\big[\partial_\rho(f\zeta)^TC\gamma_\mu u-
        \partial_\mu(f\zeta)^TC\gamma_\rho u\big]
       +O(a^2+a g_T^2)
$$

in mean. The smooth input to $D_m$ gives $m f w+O(a)$ by
its summable first moment and constant symbol, with exponentially
small wrap errors. The swapped input is the second determinant
term. Hence the diagnostic $a^2$ times the physical reading for
$\xi=\phi e_1,\ \zeta=\psi e_1$ is

$$
 -2ma\sum_{\substack{\rho\\\mathrm{axes}}} M_\rho
             \int f\phi\,\partial_\rho(f\psi)
       +O(a^2+ma g_T^2),\qquad
 M_\rho=\sum_{\substack{\mu\ne\rho\\\mathrm{axes}}}
 \big[(C\gamma_\mu)_{12}(C\gamma^{\rho\mu})_{14}
      -(C\gamma_\mu)_{14}(C\gamma^{\rho\mu})_{12}\big].
$$

Multiplication in [the spin frame](finite.md) gives
$(M_1,M_2,M_3,M_4)=(0,0,-i,-1)$.
At $\phi=1,\psi=X_4$ the third integral is zero by parts and
the fourth is $\tfrac12\int f^2$. Exchanging the profiles negates
each integral. Since $a/m\to0$, the stated singular term follows.
A single finite gauge group has no infinitesimal action insertion.


## Transfer of an ordered word

At fixed independent commuting spinor profiles use their labels
on the odd differentiations. Put

$$
 A_{i_1\ldots i_p}=q_{i_p}\cdots q_{i_1}S,\qquad
 W_0=1,\qquad W_{j+1}=(-1)^j(A_{j+1}W_j-q_{j+1}W_j).
$$

A single index $j+1$ denotes the singleton. Applying the
[finite identity](ward.md) to $W_j V$ transfers one more
derivative since $W_j$ has parity $j$. Thus

$$
 \begin{aligned}
 \langle q_1\cdots q_n O\rangle &=\langle W_n O\rangle,\\
 W_2 &= A_1 A_2+A_{12},\\
 W_3 &= A_1 A_2 A_3+A_{12}A_3-A_{13}A_2+A_1 A_{23}-A_{123}.
 \end{aligned}
$$

The derivatives act on the preceding tangents and their kernel
coefficients by [the full graded rule](first.md). Use smooth
terminal functions first. The weighted derivatives of the
plaquette factors through zeros exist by [gluing.md](gluing.md)
and [neutral.md](neutral.md). Use the complete spectator list in
[breakings.md](breakings.md), with $r$ additional breakings, and
allow the marked vertex of [stress.md](stress.md).

Expand each singleton exactly as the difference of a complete
breaking with row $\xi_i^T C$ and a current with rows
$(\partial_\mu^c\xi_i/a)^TC$, including the physical weights
in [first.md](first.md) and summing over the orbits.
At $p\ge2$ keep each site profile separate. A single block
is the ordered derivative of a **single** action term, with
parity $p$, at most $p+2$ gluino slots and weight $a^{-p/2}$.
Every varied link adds a slot at an end, each varied gluino
replaces a slot by a clover. Split the sign kernel before
differentiation at degree $\lceil\alpha^2\rceil$. In the
finite part all links and sites are within $C_p(1+\alpha^2)$
steps of the first profile. The log plaquette part is already
local. Keep the exact differentiated tail without a change
at that block. It costs $C e^{C\alpha}\alpha^D e^{-c\alpha^2}$
including physical powers, unrestricted sums and residual inverses
by [the marked estimates](endpoints.md). The estimates are on
matrix derivatives, without expanding absolute path weights.

For each monomial make the following **one** extension.

1. On every finite block of order $p\ge2$ take the test minus
   its Taylor polynomial through $4+\lfloor p/2\rfloor$ in
   relative displacements from the mean of its profile arguments.
   Hold the mean fixed. Use the straight-line Taylor rule of
   [products.md](products.md). This subtracts only on the
   block diagonal.
2. Add to the eligible edges of breakings.md every contraction
   from such a block to a different vertex, including equation
   hits. Multiply the indicator there by the indicator that no
   such extra edge occurs. Use the subset inverse of that product,
   the same localized covariance and the same equation delta.
   An edge to a breaking has only one label. Leave internal pairs
   unaltered. Use the spectator operations on the same labeled
   list as before, including the extra degree and frozen-profile
   rule at a stress mark. For a higher block tail leave all its
   slots untouched in these operations.
3. Define $\Delta_n(O)$ by the expectation of the unextended
   $W_n$ times the already prescribed $O$, minus this extension
   on the complete list, summed with the displayed recursion
   signs. The empty operations give the original product.
   Explicitly the difference is the negative of the terms with
   at least one added jet, contraction or prescription change.
   Use the original spectator subtractions on both sides when
   no new label is touched.

These are rules on finite kernels before integration. Every
new term involves only a collision of profile arguments or
a contact of range $C(\alpha^5+H)$ apart from the exterior
paths. In particular the two unextended singular tests above
are retained in this difference. No value of the odd response
enters the rule.

## Uniform bound and limit

Let $d'$ count independent positions, $Q$ the spectator gluino
slots excluding the $k$ equations and $r$ breakings, $H$ the
total stencil order including a possible stress mark. On fixed
compact supports use the ball of order
$256(d'+Q+k+H+3r+4n+2)^2$ and terminal norm at most one.
The higher blocks add at most $3n$ slots and $6n$ jet orders.
The other centered derivatives and profile expansions need at
most three extra derivatives per profile. This covers the
Fourier sum and the doubled lists of endpoints.md.

After exact mixed hits use the local replacement in estimates.
On each completed assignment the subset sum of step 2 is the
specified product of indicators, by the same binomial identity
as for a breaking. The residual spectator multiplier depends
only on its final field graph and its fully assigned vertices.
Thus no higher block can have an external edge, an odd higher
block vanishes, and an even higher block may retain any internal
pairing, including the empty one. With all other positions fixed
the cost of one such block, summed in its own variables, is

$$
 C\alpha^D a^{-4-p/2}(a(1+\alpha^2))^{5+\lfloor p/2\rfloor}
                 \le C'\alpha^{D'}a \qquad (p\ \text{even}).
$$

The bound includes even a pure local gauge derivative and all
tangent coefficients. The powers of the log factors have bounded
moments up to polynomials in $\alpha$. For the remaining vertices
use the field-component and complete-hit bounds of products.md,
allowing these finitely many additional local balls in endpoints.md.
At a marked full hit the frozen difference divided by $a$ costs
the summable first moment of its row, also inside a doubled
clover bound. Thus the total for any monomial with a higher
block is $O(a\alpha^D)$. At $s>0$ breakings without a higher
block use $O(a\alpha^D+g^s)$ from breakings.md. All constants
are uniform on the stated mass interval.

The singleton product occurs once in profile order with positive
sign before expansion, because passing the new singleton across
$j$ old ones cancels $(-1)^j$. Denote by $\mathcal J$ the
ordered mixed, curvature and terminal rule of products.md with
the slot rule of stress.md at a mark. Consequently

$$
 \langle q_1\cdots q_n O\rangle-\Delta_n(O)=
 \begin{cases}
 (-1)^n\mathcal J_{S_1\cdots S_n+O}
   [(\partial^{\mu_1}\xi_1)^TC,\ldots,(\partial^{\mu_n}\xi_n)^TC]
       +o(1),&r=0,\\
 o(1),&r>0 .
 \end{cases}
$$

Use the Euclidean gradient contraction with each current.
All derivatives precede diagonal identification, also for a
joint test. A nonzero result requires $k=Q+n$. The extension
to bounded Borel terminal readings follows from the transferred
side. This is a statement on the intermediate masses only.


## Passing the stress mark through the identity

Let $O'$ be the displaced vertex sum, $\delta_s$ its uncorrected
slot variation and $\Delta=O'-\delta_s O$ the finite prescription
change in [stress.md](stress.md). Transfer the odd derivatives,
then use the **even** identity on the product. This gives exactly

$$
 \begin{aligned}
 \langle q_1\cdots q_n O'\rangle
 &=\langle W_n O'\rangle\\
 &=\left\langle [I_{\delta_v}W_n-\delta_v W_n]O
    -W_n(\delta_v-\delta_s)O+W_n\Delta\right\rangle .
 \end{aligned}
$$

Here $I_{\delta_v}$ includes the link and signed hop changes,
the collar derivative and the full Haar and Berezin divergences.
In $\delta_v W_n$ differentiate the displayed signed product
at every factor. In an ordered action block vary the links,
spinors, every earlier clover, tangent and marked kernel
coefficient in its already differentiated expression. In
particular $\delta_v A_{12}$ is retained alongside both
derivatives of $A_1 A_2$. There is no permutation sign from
$\delta_v$. The remaining term includes every spectator and
subtraction variation. Subtract precisely $\Delta_n(O')$.
The preceding bound and limit now apply with the displacement
rule in stress.md. For a common return this gives
$-v\cdot\partial_X+(q/2-1)\operatorname{div}v$ on a marked
vertex of degree $q$. On original paths project each marked
slot onto the center **before** summing. Using the actual
bracket or the Dirac change instead gives their corresponding
marked rules, including the asymmetric profile term.

To test the joint result take $n=2$, terminal one, and the two
separated current groups of [products.md](products.md). Use
profiles linear along the desired axes on each group, cut off
smoothly inside their disjoint boxes. By invertibility of $C$
the derivative rows select any required spin contractions.
Use test factors in the two profile variables for the earlier
bumps. Put an additional common-return two-slot displacement
test of stress.md in a third disjoint box. Equation assignments
cannot cross boxes. Moving the two currents across the first
two equations has even sign. In a simple direction the value
is the displayed nonzero two-triple coefficient of products.md
times $-\int f$ from the third group. With just a central
direction use the two-equation current test there and the
same third group. The spin projection is a finite linear
combination of such profile and equation choices. The nonlocal
central curvature pairing between the first two groups is
strictly positive before its exterior sign. The third group
adds no curvature. Thus a nonzero joint test exists in every
positive Lie dimension.

## Restriction, adjoint and exchange

Use separate labels also for equal profiles, commuting variables
on even spectators, exterior variables on odd spectators and
ordered words on responses. Evaluate each sublist by the same
rule using only labels in it. Deleting a source removes its
monomials and changes none of the remaining masks, test jets or
kernel variations. The norm order does not enter a subtraction.
The skew field kernel and equation-first mixed order give the
exterior permutation sign. Conjugate spin data, tests and
matrices together. The real Taylor maps, integer coefficients,
real probability, oriented contractions and the reversed
permutation for a reversed adjoint order give the conjugate
answer. At adjacent odd response labels the sum of the two
uncorrected orders inserts their anticommutator at that exact
place. Its transferred contact is the sum of the two
corresponding $\Delta_n$ terms. The two singleton products
cancel by odd exchange with the relabeled profiles, while
all monomials containing a higher block have corrected sum
$O(a\alpha^D)$. This holds through the stress identity as well.
The finite ordering term is thereby kept before the limit.

