# Identifying a local insertion with all its incident sources

## An auxiliary evaluation of the same limit

Use the hierarchy of [the joint construction](source_limit.md)
in one parallel frame, before the finite projection. Include
[the enlarged label spaces](physical_jets.md), including auxiliary
point lifts for the pure central fields. Throughout this calculation
an equation means the **combination** of the indicated insertion,
its variations and subtractions. Never divide the Grassmann
polynomial at fixed links. We extend the
[single-copy incidence argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/many.md)
in two respects. The rows are left unprojected in charge and
the central legs themselves can be hit.

Work at each fixed side first. For the coefficient calculation
only, after [the smooth comparison](shells.md), use continuum
Gaussian moment evaluation with the mollifier at $N$ in
place of that at $t$. Use **all** the shells through $N$ in
calculating the diagonal terms in this evaluation. Keep the
original simple cutoff $N$. There is no assertion of a small
lattice error for a bump at the lattice spacing.

Indeed compare both smooth evaluations at a common level
$s<t-1$. At $t$ each ordinary nonsingleton remainder has
the bound $C_\epsilon H_t^{w_I-4+\epsilon}$, and the linear
columns agree, since there are no internal contractions of
a Wick symbol. At and below $t$ the kernels are identical.
The difference of the nonsingleton remainders at $t$ has
zero readings there, by the downward projection including
for the empty remainder. Thus the proof of the
[downward and upward sums](collisions.md) works with one
difference, with $M_{s,t-1}^{-1/20}$ on each changed
entry. The source of the ascent is the difference of the
removed projections at the common steps. No ascent through
a changed step above $t$ feeds a step below it. This uses
the reference condition $v_{r_I}=0$, and first fixes $I$
and takes $t$ above its references. The scalar tails
above $t$ are summable with first term $C H_t^{-9/10}$.
Open special paths at level $l\le t$ have the difference
of the two high covariances at one edge. Its integral is
zero and its first absolute moment is at most
$C a_t^{5-2d}$ for leg weight $d$, by the relative-coordinate
estimate of [the pure inputs](mixed_jets.md). This gains
$(a_t/a_l)^{5-2d}$ on the path in that proof. Closed
cycles converge in their original radial prescription.
A separately inserted linear source acts by its smooth
shift and ordinary pairings. Differentiating the test,
the shift difference tends to zero in every fixed derivative
norm by the same moment estimate. These comparisons use
a fixed number of additional derivatives on joint tests.
With the changed insertion in the winding proof, use the
split at $s_*$ of (1) of [the limits](source_limit.md).
At fixed $s$ the resulting difference tends to zero.
The scalar translation change uses the log of the reference
and hence has the same limit on every sublist. The argument
holds also with additional smooth closed central tests held
at the open legs. Thus we may compute polynomial incidences
in this auxiliary evaluation. The original identification
with observations at $t$ is made after computing its
coefficients. All powers in the rest of this proof refer
to the auxiliary evaluation.

## The equation basis with central legs

Use the raw rows of [the two variations](deletions.md),
allowing any central Wick monomial on the multiplier. For
a *central* equation take the Wick polynomial of the
multiplier and the differentiated central field together.
Use $\phi_N*\phi_N$, the convolution of the two real even mollifiers, with the
appropriate transition. In field order the contact
kernels at distinct ends $x,y$ before their smearing on
profiles are exactly
$$
\begin{aligned}
 (\gamma\cdot\partial_x)K_{\rm spin}^{[N]}(x-y)
      &=-C^{-1}(\phi_N*\phi_N)(x-y),\\
 \sum_{\substack{\mu\\\mathrm{axes}}}
 \partial_{x,\mu}K^{[N]}_{\mu\nu,\rho\sigma}(x-y)
      &=(\delta_{\nu\sigma}\partial_{x,\rho}
               -\delta_{\nu\rho}\partial_{x,\sigma})(\phi_N*\phi_N)(x-y).
\end{aligned}                                                       \tag{1}
$$
The first uses the Clifford square. In the second, the
two terms with three different derivatives cancel by
commutation, the other two use $-\partial^2 G_{\rm per}$,
and the derivative kills the harmonic subtraction. Their
further derivatives have the same support of radius
$a_N/8$. Each hit pairs the equation with one slot on
the remaining product, skipping its own multiplier,
by the Wick subtraction in that block. Use the sign of
moving the hit ends together through the actual ordered
letters. Remaining legs of the multiplier and of the hit
vertex are put into one Wick block by allowing every
positive pairing **between** these two blocks. This
formula is still valid on Grassmann sources. For simple
equations apply (2) of [the variations](deletions.md)
before this central rewrite, also across both struck blocks
in a double hit. No $K^{[N]}$ pairing has an unscaled
price after the two corresponding factors $a_N^d$.
Its differentiated version costs only a fixed power of
$b_N$ in the test units. The orientation of an inserted
central spin differs from that of an operator slot
by the conversion in [the free integral](free.md).
Equation (1) uses the former.

For the total derivative row use the difference of
the whole stencil, with a central Wick symbol at its
translated position, and add the stencil on the centered
difference of the profile. The sum is exactly zero.
Its leading reading is the product derivative, including
the derivatives on all central legs. Indeed the central
test polynomials translate by the very same site step.
Use $a_N$ units on their derivatives in this leading
calculation, just as on profile derivatives. The shifts
of a closed polynomial are closed. The Wick ordering is
translation invariant.

Select multipliers giving a basis of (2) of
[the free rank calculation](rank.md) with all these
constituents. Each simple row has the old triangular
leading value tensored with the prescribed central
monomial. Each central row has its specified leading
value exactly on the open Wick variables. Each total
difference has that of the linear total derivative
at its leading count. There are no lower-count changes
from central self-pairings. Thus the same triangular
minor has bounded inverse on each fixed roster.
This proof uses the basis of the *unprojected* rows,
including their actual lower-count errors. An axial
projection of a single deletion on a sector with
different index character would be unjustified.

For a raw insertion supported on one connected list $A$
of occupied positions use the cost
$$
 C_{\eta,A} H_N^{w_A-4+\eta},\qquad
 w_A=4+\sum_{\substack{i\in A\\\mathrm{positions}}}(\Delta_i-4).
                                                               \tag{2}
$$
Here $\Delta_i$ includes all specified profile derivatives
and $\eta$ can be taken arbitrarily small and positive.
Use the rooted norms of [the open estimates](mixed_jets.md).
For total derivatives the derivative price in scaled
units is logarithmic. A pure integrated occurrence is
split over cells, each of volume $a_N^4$ with all
arguments retained. Its $a_N^{-\Delta_i}$ physical
cost gives (2). A consumption of one or two disjoint
nonempty unused blocks adds precisely their excesses
$w_I-4$ in (2). For a simple link hit only a bounded
number of stencil displacements occur, with a loss
at most a fixed power of $1/t_N$. For a slot or double
hit the **same** marked chain runs to all deleted
ends. Its $n$ blocks allow at most
$C_{J_N}(1+n)^{C_{J_N}}$ for reanchoring, derivatives
and all profile positions, with cover $C(1+n/b_N)$.
Use the grouped block norm and differentiated face
estimate of [the raw rows](deletions.md). For a central hit
use (1) in units of $a_N$ on the equation and the hit.
There are boundedly many cells, and (1) times
$a_N^{2d+1}$ with the corresponding further derivative
powers is bounded. The same calculation applies to a
specially integrated source inside a cell. Keep its
position in the test. These statements establish (2)
for a new single occurrence. They do not require any
differentiation of the auxiliary tests.

## A raw decomposition at the incident weight

Use [the effective projection](equations.md) through
$w_A$ in the **joint** profile and open central units.
At zero open degree its minimum positive weight is
$3$ or $7/2$, and at positive open degree keep also
the simple unit. If there is no reading at this top,
use the first available larger weight, with gap at
least one. A pure scalar is extracted on its actual
support. From (1) of [the linear transfer](mixed_jets.md)
and the joint inverse, the unprojected remainder
propagates with $C_j L^{3-w_A}$, the inverse with
$C_jL^{w_A-4}$, where $L=L_{s+1}$. Hence the
missing shifts sum with ratio at most $C_j^2/L$.
In particular the basis minor of the last section
survives this projection, since in $a_N$ units the
change costs $L_N^{-9/10}$ as in the singleton
calculation. For an $a_s$ reading of a differentiated
central argument use its ordinary rescaled monomial
at that level. Its translation contributes $L^{-i}$
at order $i$ and bounded lower terms. This gives
the singleton inverse bounds in these units as well.
The central monomials of these equation rows are
at a bounded displacement in $a_N$ units, so the
singleton $a_s$ test bounds apply. For general
incidences retain $\rho_s$ until after projection.

The span in reference coordinates of the effective
equation basis has the same limit as the full
separated null plane. Here is the verification for
the enlarged system. For a bounded vector on the
finite plane the row coefficients in bare units
are bounded by $C_\eta H_N^{\bar w-4+\eta}$ at
singleton top $\bar w$, by its minor and the
inverse-product estimate. The effective difference
obeys (1) of [the equation proof](equations.md),
since the two estimates of the preceding paragraph
are exactly its two recursion bounds. Against a
separated exterior the raw rows vanish at that
precision, using (1) here and (2) there.
The scalar difference is a common number from the
reference. Apply the scalar Taylor estimate and
the winding estimate there, and then the two limits.
The plane lies in the separated null space. Equality
follows from [the product dimension](physical_jets.md).
This works also on the reference alone. Therefore
one may fix complements and invert finite detecting
systems there. Tested in the other sectors the same
rows give the same replacements, including the
one-point number times the sector's empty factor.

Take normal jets $g_\beta$ by using $x=x_0$ and
$u_i=x_i-x_0$ for $i\ne0$ in $A$, with remaining
coordinates untouched. Apply the change of variables
only on the diagonal lift of the effective projection.
Thus $\partial_0=\partial_x-\sum_{\substack{i\ne0\\
\mathrm{positions\ of}\ A}}\partial_{u_i}$ and the
other partial derivatives are normal. The coefficient
of $g_\beta=\partial_u^\beta\Phi|_{u=0}$ has the
additional $a_N^{|\beta|}$ up to fixed powers of
$b_N$, leaving (2) at $w=w_A-|\beta|$. Split it in
reference units into the fixed complement and the
finite equation plane. Denote the complement vector
by $c_{\beta,N}$ and put $K_N=1+\sum_{\substack{\beta\\
\mathrm{normal\ orders}}}|c_{\beta,N}|$. It has at
most polynomial growth by bounded transversality
in reference units. Subtract its actual bare lift
**before** estimating the other part. The latter
costs at most $C_\eta K_N H_N^{w-4+\eta}$ by the
inverse and the basis minor. This avoids using the
possibly large reference norm of a null direction
to bound the error of its raw representative.

Consequently for any such insertion $U_A$, writing
$O_N^{\rm ns}$ for the nonscalar part of the original
point column, we have
$$
 U_A=\sum_{\substack{\beta\\\mathrm{normal\ orders}}}
       O_N^{\rm ns}(c_{\beta,N};g_\beta)+R_N+G_N,\qquad
 \|(G_N)_s\|\le C_\eta K_N H_s^{w_A-4+\eta}M_{s,N}^{-1/20}.       \tag{3}
$$
Here $R_N$ is a sum of unprojected raw equation
rows at cost (2) times $K_N$. The error includes
the numbers at their extraction levels. Indeed
the change from $g_\beta$ to the joint test costs
$C\rho_s^{-|\beta|}$. For a variation at any later
step restore the actual support of the original
row. This assertion includes identity outputs at
positive open degree. A strictly numerical term
has no field projection.
