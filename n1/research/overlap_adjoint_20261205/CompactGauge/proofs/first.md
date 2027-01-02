# The first complete balance at physical weights

## The gluino shift

Let $q_\xi=a^{-1/2}Q_\xi$ be the odd variation of [ward.md](ward.md),
with smooth commuting spinor profile $\xi$ on a compact physical lift
and signed continuation. Place equations before ordinary gluinos and
the ordered vertices of [products.md](products.md), or permute with
the corresponding exterior sign. We now compute the shift on each
labeled gluino individually in the unmodified measure on the
[elementary domain](endpoints.md).

For the gluino part alone on an ordinary probe replace its slot by

$$
  2 a^2\sum_{\substack{p\\\mathrm{planes}}}
                         R_x Y_p(x)\gamma^p\xi(ax).
$$

At an undifferentiated invariant product of $q$ gluinos replace
the chosen slot in its actual color position by
$2\sum_{\substack{p\\\mathrm{planes}}}Y_p(x)\gamma^p\xi(ax)$
and use weight $a^{4-3(q-1)/2-2}$. These weights subtract $1/2$
from the original exponents. Multiply by the sign of passing
**all** preceding odd slots, including equations. Then apply
the mixed rule of products.md to the shortened list. A surviving
reading requires $k=Q-1$ and has $-C^{-1}$ per mixed hit,
the same white or exact-form curvature contraction and the same
terminal law. For a one-slot invariant the shifted vertex is just
a curvature smear. This includes an invariant central slot.

Indeed gluino variation fixes the contact kernels and only matchings
omitting the selected slot contribute. Moving a selected pair across
that slot changes its removal sign by the same parity as the change
of the shift sign. A changed product still counts once in the field
degree estimate whenever it has remaining slots. The profile is
evaluated at the actual site, outside any test derivative on its
old argument. The complete assignments therefore agree exactly
with the stated rule. Remaining field components obey the positive
power estimate of products.md also with the profile as a separate
test argument. Fourier separation then gives the uniform $o(1)$
error on the same joint ball.

Equivalently the sum of these shifts equals
$\langle(q_\xi^\lambda S)O\rangle-
\langle q_\xi^\lambda|_{\rm eq}O\rangle$ by Berezin translation,
where $O$ includes the spectator prescriptions and $S$ is the
total action. The first insertion is
$2a^{-1/2}\sum_{\substack{x\\\mathrm{sites}}}
 \xi_x^TC(G_x/g_0)\cdot(D_m\lambda)_x$ per orbit.
The second replaces each equation by
$2a R_v[D_m((G/g_0)\xi)]_v$ with its original spin projection
and slot sign. Its self-correction is fixed by this shift.

For example order one equation, $a\lambda^TC\,\mathrm{chir}\,
\lambda/2$ and a curvature in plane $p$ of the same color as the
equation. The intrinsic bilinear variation is
$-2a^{1/2}\xi^TC(G/g_0)\,\mathrm{chir}\,\lambda$ since
$G^TC=-CG$. The one-vertex subtraction is fixed. The preceding
equation and its mixed contraction each supply a minus. Multiplying
the equation component by $C_{\delta\alpha}$ gives, on a simple
direction,

$$
 -2\kappa\int(\xi^TC\gamma^p\,\mathrm{chir})_\delta
                              \Phi(X,X,X)\,d^4X .
$$

The matrix is invertible. For a central direction use the central
pairing on the first two identified arguments and the third instead.
In one cell choose matching radial bumps at the two resulting
arguments. The covariance is half the identity on planes there.
This gives a nonzero example also in an abelian theory.

## The finite change of contacts

Let $O$ contain all elementary probes, undifferentiated singlets,
their contacts and terminal reading. Denote by $H_{B|O}$ and
$H_{S|O}$ the same corrected word followed by the original
$a^{-1/2}B/g_0$ and $a^{1/2}S_\mu/g_0$, respectively.
Use the sum over orbits, including the corresponding profile
component in the variations. Let $H_B,H_S$ include the new
[breaking contacts](breakings.md) and [current contacts](products.md)
respectively. Put $\Delta_B=H_{B|O}-H_B$ and
$\Delta_S=H_{S|O}-H_S$. These are explicit finite lists:
take the negative of all nonempty additions involving the new
field, including its contractions into earlier contacts. At no
selected new edge the prescription on $O$ is precisely unchanged.

By the exact change of variables in ward.md and centered summation
by parts, writing the row applied to the appended spinor in brackets,

$$
 \begin{aligned}
 (-1)^{k+Q}\langle q_\xi O\rangle
 -\Delta_B[\xi^T C]+\Delta_S[(\partial_\mu^c\xi/a)^T C]
 &=H_B[\xi^TC]-H_S[(\partial_\mu^c\xi/a)^T C]\\
 &=-\mathcal J_{O+S}[(\partial_\mu\xi)^T C]+o(1).
 \end{aligned}
$$

Here the current direction is contracted with the Euclidean gradient,
$\partial^c$ denotes the fine centered difference, and
$\mathcal J_{O+S}$ is the mixed and curvature functional of
products.md with one extra current. It can be nonzero only at
$k=Q+1$. Moving the appended odd insertion to the front gives
$(-1)^{k+Q}$ since contractions preserve parity. The derivative
acts in its own test argument before any diagonal identification.
The physical centered derivative differs from the smooth derivative
by at most $C a^2$ times the third derivative. Use the order $M+3$
of endpoints.md with the extra argument included. The error is
uniform on that ball by the full breaking bound and the current
extension.

For clarity the first term varies **every** occurrence. Use
$q_\xi U=a^{-1/2}vU$ with the two-end velocity of ward.md,
$q_\xi U^{-1}=-U^{-1}(q_\xi U)U^{-1}$, summing within each path
in order, differentiating the terminal function in all its
arguments and applying the Lie projection after varying all
four clover leaves and their adjoints. Use the graded Leibniz
sign at each slot. For a row $A\lambda$ vary both $A$ and the
field. In the negative half quadratic of the equation tags replace
its matrix by

$$
 (q_\xi F)D_m C^{-1}F^T+F(q_\xi D_m) C^{-1}F^T
                       +F D_m C^{-1}(q_\xi F)^T,
 \qquad q_\xi D_m=a^{-1/2}
       \sum_{\substack{e\\\mathrm{links}}}v_e\cdot X_e D_m .
$$

Keep the left tag order. In the covariance polynomial vary each
occurrence of $Q'$ and its adjoint by the real-link derivative
of its actual truncated expression. In each power replace a
factor by $-(q_\xi Q')(Q')^*-Q'(q_\xi (Q')^*)$ in all positions,
then take the skew part. Test jets do not vary under these changes.
Use smooth terminal functions to differentiate, extending the
combined identity to bounded Borel readings by its right side.
This bounds the combination using only $\|h\|_\infty$. The
individual terms before cancellations need not have this bound.

For elementary equations and ordinary rows alone the stronger
unextended breaking estimate in breakings.md holds. An unhit
appended current there must contract with an ordinary row.
On the center its local kernel together with the current and
ordinary weights yields $a^3$ times one free clover sum, hence
a gain $a$ by the central smear bound. On a simple component the
ordinary endpoint count gives the same gain from the two half
powers. A hit current reduces directly to the curvature test.
Thus the earlier higher-derivative contact operations are unnecessary
on this subfamily. With explicit curvatures [the unsubtracted
diagnostics](poles.md) are retained in the finite change.
At separated arguments all changes have the support property of
products.md and breakings.md. No massless physical claim is made
from the intermediate family.

