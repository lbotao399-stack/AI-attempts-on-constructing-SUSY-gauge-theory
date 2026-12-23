# The signed first Ward variation on the common physical hierarchy

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
D02, E07 and E10 at D03–D04 and E12. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December UTC.
Use [hierarchy (1)–(4)](wilson_joint_current_hierarchy_dec23.md)
and [its proof](wilson_joint_current_count_dec23.md).

## 1. Which variation has a limit

Let $O$ here denote the entire ordered no-front insertion
of hierarchy §1 with the ordinary Taylor pairs of §2 and
with the original quadratic equation correction. Take a
smooth scalar terminal test $f(W)$ and a smooth commuting
four-spinor $\xi$ in the front argument, compactly
supported in the same lifted frame. Use its antiperiodic
extension in the true time direction. First take the joint
test separated between this argument and the other positions.
Brackets denote the original signed $Z_1$ reading. For
$H_S,H_B,H_{\rm contact}$ write the bracketed arguments
for contraction of the indicated front covector and integration
against $f$ and product probability Haar in $W$. All other
arguments retain the original no-front test.

For the full odd derivation $Q_\xi$ of
[Ward (15)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md),
$$
 \boxed{\begin{aligned}
 &(-1)^{k+l} a^{-1/2}
       \left\langle Q_\xi\big(O f(W)\big)\right\rangle
                -H_{\rm contact}[\xi^T C,f]\\
 &\qquad =
 H_B[\xi^T C,f]
       -H_S[(\partial^{c\mu}\xi/a)^T C,f] .
 \end{aligned}}                                                     \tag{1}
$$
The current slot is $\mu$ in the second term with the
Euclidean contraction. Indeed use the sign and neighbor
shifts of (21) there, multiply by $a^{-1/2}/g$, and move
the odd front past $k+l$ slots. Removing any number of
equation–equation pairs in the correction preserves this
parity. The original breaking against $O$ is exactly
$H_B+H_{\rm contact}$. The variation on the left includes

* all hopping and gluino variations in the equation rows
  and the derivative of their quadratic correction,
* the varied local fields, both link orientations, path
  occurrences, patch coefficients and observed products,
* the variation of the whole terminal multiplier, with the
  sign from moving the odd derivation past $O$.

The positional Taylor operations on $O$ are fixed numbers
at fixed sites. In particular (1) does not assert a Ward
identity after discarding the variations of any gauge
transport. It is valid with every Grassmann zero sector.

For fixed $f$ the left side tends, at any common mass limit, to
$$
       -\mathcal J_S[(\partial^\mu\xi)^T C,f].                        \tag{2}
$$
Here $\partial^\mu$ is the physical derivative and integration
in the terminal variables is product probability Haar. This
follows from hierarchy (4) since the central difference divided
by $a$ tends to that derivative in the indicated test norm.
For varying observations the difference from the same formula
with their own Haar integrals and current masses tends to zero
uniformly for $\|f\|_\infty\le1$ and smooth $f$. This bounded
statement is for the **combination** in (1), without a bound
on individual differentiated multipliers by their sup norm.
One can equivalently take the Fourier density distribution
of the variation by transposing its terminal derivatives.
The right side of (1) determines that density in
$\mathcal A_s$ at each fixed $s$. A nonsmooth bounded
multiplier is allowed there by integration, without
differentiating such a multiplier.

For general compactly supported smooth joint spinor tests
read $Q$ by linearity in its front parameter at each other
site tuple. Fourier expand on a larger box with a cutoff in
each argument. Separated inputs give (1) term by term at
fixed cutoff. Both sides extend by the right side, bounded
uniformly by $C$ times the joint $C^{8d+3}$ norm and
$\|f\|_\infty$, using the first physical derivative of
the test in the front argument. Smooth Fourier approximation
in that norm and (4) give (2). Equivalently use the actual
partial difference in the front before evaluating any
coincident positions. In particular the derivative on the
right of (2) is not a derivative of a restriction to a
diagonal.

## 2. A necessary subtraction and an unsubtracted domain

For one equation and one explicit clover without other
insertions there are no ordinary Taylor pairs. By
[the pole (2)](wilson_joint_current_pole_dec23.md)
and hierarchy (4), the triple contribution
$H_{\rm contact}$ has exactly the same leading
inverse-spacing coefficient as the raw breaking. Thus
(1) removes a term that really occurs in the signed measure.
Its prescription uses the local contact in the finite
minor, not just the leading asymptotic coefficient.
The current (3) of the hierarchy is retained.

For a joint test supported away from the clover–ordinary
diagonals and away from simultaneous coincidence of the
breaking, any one equation and any one clover, **no**
additional operation contributes eventually. Indeed all
eligible triples have $X_u=X_v$ in the Taylor evaluation
with the breaking argument within distance $a$ of $X_v$.
At a fixed positive separation all the corresponding
test jets vanish, also with disjoint other pairs. This
leaves the original equation subtraction. If only the front
is separated from the remaining positions the ordinary
prescription still acts inside the spectators, but the
breaking has no extra contact. The divergence response in
(2) then vanishes by the support of $\mathcal J_S$.

## 3. Common limit and compatibility at this order in the current

For example take $m=0$ at every cutoff and one allowed $L$
per $N$ for the **entire** mass cap. The lower bound on
$L$ is independent of the source order. The same argument
works on every such cylinder sequence with $m\to0$.
The limiting free patch integrals are continuous in $m$
by [errors §1](wilson_magnetic_errors_dec23.md). All orders
and all test boxes use the same $N,b,a$ and the same
terminal physical grid of side $1/36$. The bound for
each fixed list in hierarchy (4) is uniform over its
specified smooth-test unit ball. Thus no choice of a
different subsequence for another coefficient, order,
box or terminal list is necessary.

For the elementary insertions and the first variations one
can check the following properties directly.

* For the empty list the terminal law is product probability
  Haar with integral one. On enlarging the observed list,
  integration over the added edges sets exactly their
  Fourier labels to zero. This holds for the original
  densities and passes to their limits. Conditional ratios
  converge to the same constant densities. At finite cutoff
  marginalization of ratios uses the actual vacuum weight.
* Multilinearity and the exterior permutation signs follow
  before the limit by the ordered minor. The ordinary
  subtraction acts on the original labeled slots. The
  triple uses each eligible left derivative with its sign,
  including the sign of every assigned partner. Relabeling
  the inputs carries the complete family of terms into the
  new one. Setting any source to zero leaves exactly the
  coefficients on the remaining list. In particular
  the same $H_0$ in hierarchy §2 works at every fixed order.
  This is restriction of generating coefficients, not
  integration over a fictitious position of a deleted
  insertion.
* At the limit an equation meets an ordinary row with
  the positive $C^{-1}$ in equation-first order, or
  the gluino of the current with the spin tensor in
  hierarchy (3). Expanding the relevant determinant
  along that row gives the corresponding lower-order
  elementary tensor after identifying the contact sites.
  The other slots preserve their order. In a patch the
  assignment costs $a^{3/2}$ at a fixed fine site and
  has vanishing limit as proved in the count. The breaking
  itself tends to zero in this prescription. This does
  not license dropping the contact on the left of (1).

These are elementary transported coefficients, unscaled
even patch averages, and **one** current or breaking. They
do not include all local composites at their own scaling
dimensions or a product of two independent currents. The
bare choice $m=0$ above selects no interacting critical
trajectory. In particular neither the vanishing separated
response nor the nonzero equation contact fixes a physical
supercharge.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
