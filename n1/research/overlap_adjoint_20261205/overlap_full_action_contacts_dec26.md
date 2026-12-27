# Local contacts of every equation on the original polynomial hierarchy

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11, E12.2, E13.2, E14.2, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Rows §§1–4](overlap_full_action_rows_dec26.md)
  **7806c08a6dffa6b42b490cb3f493af8e09f7590b**.
* [Projection §§1–4](overlap_full_action_projection_dec26.md)
  **477ac56aa43fbedf84ab6a8dc4b367103c7b766b**.
* [Averaging §§1–4](overlap_full_action_averaging_dec26.md)
  **e10906b305aa1300233302096970da6d07cef745**.
* [Equations §§1–4, (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Columns §§1–4, (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Step §§1–2, (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fixed marks §§1–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Breaking §1 and (16)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§1–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits §§1–4, (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Short §1 and Theorems 1, 3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Derivative convention §4, (8)](overlap_schedule_derivatives_dec26.md)
  **fbdcb76d2c635202ced943ba9b9ca62f88abf29e**.

## 1. The identity

Use the common schedule of the massless adjoint
Majorana overlap, four antiperiodic spin axes,
periodic SU(2) links and trivial center background.
All saturated coefficients enter, with a single
vacuum denominator. Take the microscopic limit
at fixed period before the selected period limit.
The hypotheses in the cited results remain in force.
No assumption on the vacuum energy is used here.

Let $T_N$ be the products of Short §1 at period $d$,
cutoff $N$, with the scalar prescription of
Translations (5). Take the linear extension in
the single labels, retaining each independent
polynomial as in Short. A profile derivative in a
label acts on its own position **before** all
restrictions. For the derivative convention (8)
use precisely that sublist and linear extension.
At fixed top use the reference of Equations, converting
to the individual field references by Short (3)–(4).
These triangular changes at fixed levels have
bounded matrices and inverses, converging in the
two limits. In particular a field of top $b$
is a fixed finite combination of labels $v$ of
weight $w$ on test derivatives of orders at most
$b-w$. This statement concerns the coordinates
including the derivatives. We do not equate an
independent polynomial column with a derivative
inside a product.

Write $T$ for the resulting products in four-space,
$\omega$ for their expectation and $\overline O$
for $O$ with its actual one-point mean removed.
A bar on an **insertion** in $T$ means this same
linear substitution, with its number multiplying
the product on the other slots. Use actual
finite means in $T_N$ when bars are present.
The label at position $0$ is $V$ of total weight
at most $\Delta_0$ in the null space of Equations
(15). Thus $\overline O(V)$ pairs to zero with all
separated local words. The other positions, with
labels $O_i$ of tops $\Delta_i$, form a list $I$.
They can include both currents, any component of
the stress tensor, further equations, and all
local polynomial fields. Allow any coincidences,
including those at $0$.

For $A=\{0\}\cup J$ with $J\subset I$ define
$$
      w_A=\Delta_0+
            \sum_{\substack{i\in J\\\mathrm{labels}}}(\Delta_i-4).
$$
Use the common point $x=x_0$ for the normal
derivatives $g_\beta$ of Projection (2) on $A$,
with the remaining arguments untouched. Fix a
complement of the separated nulls at each top
and parity as in that note.

**Theorem.** There are unique coefficients in these
complements and numbers giving the following
identity on every smooth compact joint test $\Phi$
and beside every fixed exterior word $W$ of the
selected limits as in Equations Lemma 2(b),
with the following separation. Every local
support and every observation read of $W$
has positive distance from the projections of
the support of $\Phi$ onto **all** active
positions including $0$, with the read margins
of Reflection §5. Coincidences internal to the
local products in $W$ are allowed.
$$
 \boxed{\displaystyle
  \omega\big(T(\overline O(V)\,O_I)(\Phi)\,W\big)
   =\sum_{\substack{\varnothing\ne J\subset I\\
                              \mathrm{incident\ labels}}}
      \pm\,\omega\big(T(C_A\,O_{I\setminus J})(\Phi)\,W\big).
       }                                                            \tag{1}
$$
Here $C_A$ is the following insertion on the
diagonal of $A$.
$$
     C_A(\Phi)=
       \sum_{\substack{\beta\\w_A-|\beta|\ge w_0}}
                 \overline O(c_{A,\beta};g_\beta)
       +\sum_{\substack{\beta\\|\beta|\le w_A}}
                         n_{A,\beta}\int g_\beta(x)\,d^4x .          \tag{2}
$$
$w_0$ is $3$ or $7/2$ in the respective parities.
The first coefficients have total top at most
$w_A-|\beta|$. The second sum is absent in odd
parity. An empty range gives zero. The first
sum in (1) uses the **completed** products of
the fields in (2) with the remaining labels.
Each number acts on the test before evaluation
on the remaining positions. In physical word
order move the labels of $A$ to the front
preserving their internal order, with the
fermion sign of that shuffle. Use Rows (4)–(5)
in computing the coefficients before conversion.
The coefficients are multilinear, agree on
sublists and are independent of $\Phi,W$.

The result turns the combined variation in
Equations (18) after subtracting its mean into
a sum of local field insertions and numbers.
This includes all three relations of Equations
(1) in their limiting spaces. For a single
current the recursive contact method also
appears in the parallel work of OpenAI Dot
cited in Rows and Projection. Below we use
the microscopic scalar average on every newly
introduced remainder, and determine both
types of coefficients by one finite invertible
matrix at each step.

## 2. A fixed list of detecting tests

In the proof first omit the bars and include
$J=\varnothing$ on the right. Use the uncentered
field $O(c_{A,\beta})$ there and write the scalar
at this stage as $\widetilde n_{A,\beta}$. All
calculations of contact coefficients will be for
this choice. The final adjustment is in §4.

For a vector $c$ in one of the fixed complements,
the maps
$$
       c\longmapsto \omega(O(c;g)W)-
                                \omega(O(c;g))\omega(W)
$$
for separated local spectator words $W$ and smooth
compact $g$ separate points by the definition of
the null space. Use all normal derivatives allowed
in (2). To isolate one, take
$$
         \Phi(x,(x+u_i)_{i\in J})=
               g(x)\frac{u^\beta}{\beta!}\chi(u),
$$
where $\chi$ is compact smooth and one near zero.
All other derivatives in (2) vanish at $u=0$.
Choose the support of $\chi$ small enough to
preserve the exterior distances. Apply the
connected tests first, then $W=1$ with $\int g=1$
for the numbers. Hence the whole list of linear
forms given by the ordinary, uncentered
expectations on these tests separates the
finite coefficient space of this $A$.
In particular one can choose a square invertible
matrix $P$ of these ordinary tests. This argument
applies in ordered positions, before imposing
permutation identities among repeated labels.
For the zero-dimensional space take the empty
matrix.

Write $P_{d,N}$ for this matrix with the ordinary
$T_N$ evaluations in the field columns, keeping
the continuum integrals in the numerical columns.
All its entries converge in the required order
by Limits §§1, 4, Short and Translations. Thus
for a constant $C$ independent of $d,N$, eventually
in that order,
$$
               |v|\le C |P_{d,N}v| .                               \tag{3}
$$
For example take twice the norm of $P^{-1}$
and impose $2\|P^{-1}\|\|P_{d,N}-P\|\le1$.
This requires no lower bound at the cutoff
that is uniform in the onset as $d$ increases.
The tests are used to bound coefficient arrays
that are defined before a choice of test.

## 3. Completing a contact before enlarging it

Use $S$ for the corrected microscopic exponent
on the ordinary list $I$. Extract the coefficient
linear in the source at $0$ from the corrected
product on $\{0\}\cup I$. Before taking the
expectation it has the form
$$
      \left(\sum_{\substack{J\subset I\\\mathrm{incident\ sets}}}
              (U_{A,N}+s_{A,N})\right)e^S .                        \tag{4}
$$
Every summand includes its own sources. Thus
the coefficient of the full list in each term
uses exactly the complementary sources of $e^S$.
This is Equations (18a) with its one-label
part included. At first $U_{A,N}$ is the field
part of that exponent block and $s_{A,N}$ its
subtracted numerical part with its actual sign.
The following two properties hold initially.

* $U_{A,N}$ has (1) of Projection with $b=w_A$.
  This is Rows (2) for an original compact
  stencil. A subsequent $U_{A,N}$ can also be
  a sum of the connected chains of Rows §3
  or the analogous fixed stencils with new
  coefficients.
* $s_{A,N}$ is a scalar of the form (3) of
  Averaging, with polynomially bounded
  coefficients and the indicated degree limit.
  This follows from Products §§2–4 and the
  actual $P_N$ of Translations. For a singleton
  the full scalar is subtracted. Each such
  scalar still reads a profile at one descendant,
  with derivative count bounded by that of the
  starting stencil lift. There are polynomially
  many sites, and the elementary coefficients
  have polynomial bounds from Products (6) and
  the linear maps there. Here is a direct bound on the
  individual mesh coefficients. For a singleton, a single child's
  profile and its derivatives at the original
  address pass through every linear map without
  any new differentiation of that profile.
  At sufficiently high levels $s$ the lifted
  arrays of Products (3) have the profile norm
  with $\rho_s$. To bound the separate mesh
  coefficients, interpolate a unit jet at one
  microscopic site by a fixed bump of radius
  $a_N/3$ with the prescribed Taylor polynomial.
  Its norm through any fixed required test
  order is polynomial in $M$. Apply Products
  (6) at every $s$ and sum over roots and
  levels. This proves the assertion also before
  averaging. Derivatives in a field label
  merely use the corresponding extra jet order.

Process (4) by increasing $|A|$. At the beginning
of the step for $A$, all smaller incident sets
have already been replaced by their completed
contact insertions plus errors controlled **on the
whole list**. The two properties still hold
for the pending summands. Apply Projection (3)
to $U_{A,N}$, obtaining the single field parts
with coefficients $c_{\beta,N}$, the equations
$R_N$ and the remainder $G_N$. Let
$K_N=1+\sum_\beta |c_{\beta,N}|$ as there.
We first determine the coefficient on $A$
itself.

For the moment give this step only the list $A$
and an exterior word at a fixed distance. No
unused active position remains. Make the first
sum in Projection (3) into the ordinary single
fields by **subtracting** their signed exponent
numbers from $s_{A,N}$. Drop $R_N$ under the
expectation with error (7) of Rows, with its
polynomial multiplier. Apply Averaging (2) to
$G_N$. Only the numerical $H_A$ occurs for this
list. Hence the new scalar is
$$
           s_{A,N}-s^{\,\mathrm{single}}_{A,N}-H_A,                \tag{5}
$$
where the middle term is the sum of the numbers
just used in completing the fields. Its derivative
order is at most $w_A$ by (2) and the singleton
rule above. By Averaging §4 replace all terms
of (5) by their continuum diagonal integrals.
Use the derivative change of Projection §3.
All terms with a positive tangential derivative
integrate to zero. The remaining numbers are
$\widetilde n_{\beta,N}$ on the $g_\beta$.
The cost of this replacement is smaller than
$C_d M^{-1/20}$ on any fixed test, since even
before (3) all coefficients grow at most
polynomially by Projection and (5).

In using Averaging with exterior local fields
include them in the product estimate. Any new
diagonal joining such a field to $A$ is zero
by the distance. The ordinary starting product
factorizes there by Products §4. The new
remainder before subtraction can itself have
tails, and the estimate retains them.

Denote by $Y_{A,d,N}$ the column of the tests
in §2 on the original product on $A$ with
the completed terms for all **proper** incident
subsets subtracted. Include the signs and
the actual finite coefficients for those terms.
By induction these coefficients are bounded and
converge in both limits. Thus $Y_{A,d,N}$ is
bounded and has the iterated limit $Y_A$, by
the convergence of the completed products.
Writing $v_{A,d,N}$ for all the $c_{\beta,N}$
and $\widetilde n_{\beta,N}$, we have
$$
     |Y_{A,d,N}-P_{d,N}v_{A,d,N}|
        \le C_{A,d} M^{-1/20}(1+|v_{A,d,N}|).                      \tag{6}
$$
The coefficients on the right of this estimate
come from (4)–(5), not from solving a system on
the testing words. In particular (6) is a
simultaneous estimate. It includes all earlier
errors, with a finite enlargement of the
constant. For an empty coefficient space it
is the same error assertion on each test,
without a linear solve.

Choose $N_0(d)$ larger to make $C C_{A,d}M^{-1/20}$
at most $1/2$ in (3), (6). Then
$$
    |v_{A,d,N}|\le 2C|Y_{A,d,N}|+1,\qquad
    \lim_{d\to\infty}\lim_{N\to\infty}v_{A,d,N}
                              =P^{-1}Y_A .                         \tag{7}
$$
At every sufficiently large fixed period the
matrix and the test column have limits, the
limiting matrix there is still invertible, and
the error in (6) tends to zero. This proves
both limits in (7) without a choice of further
subsequences of the coefficients. All estimates
for the argument can use constants independent
of the selected large periods after their
respective onsets for bounded quantities in
(7). The vanishing error itself is at fixed
period. In the first step there are no proper
subsets in $Y$.

**Return to the larger list before passing to
the limit.** For every remaining active list
perform the following replacements at that
same $d,N$.

1. The single field parts times $e^S$ become
   the ordinary, fully completed insertions of
   the fields with coefficients $c_{\beta,N}$
   on $g_\beta$, minus the missing signed
   exponent terms. The singleton numbers have
   already been included in (5). All other
   missing terms involve a nonempty set $B$
   of unused labels, times the ordinary
   exponential on the rest. This is exactly
   (18a) of Equations, with the completed
   insertion on the other side. A weight
   $w'$ on $l$ profile derivatives in the
   field on $g_\beta$ has
   $w'+l+|\beta|\le w_A$. By Products (6)
   the field part of a missing term at $N$
   costs at most
   $$
       C_\epsilon M^{w'-4+
             \sum_{\substack{i\in B\\\mathrm{labels}}}(\Delta_i-4)
                  +l+|\beta|+\epsilon}
                       \le C_\epsilon M^{w_{A\cup B}-4+\epsilon}.
   $$
   The derivative factors come from applying
   the lift to the genuine diagonal test.
   The corresponding numerical term has total
   derivative order at most $w_{A\cup B}$.
   This uses the references of the actual
   product, even when they differ from the
   reference for all the original positions.
2. Use the **exact** equation (17) of Equations
   on $R_N e^S W$. The terms of Rows (4)
   give new raw insertions on $A\cup B$ with
   $B$ nonempty. Equations (9)–(10) of Projection
   and (7) here give (3) of Rows. Its (6)
   proves the first property for every new
   insertion, with (7) there for exterior
   differentiations. No error for a unit
   reference vector is multiplied by an
   unbounded null direction.
3. In the expectation replace $G_N e^S W$ by
   the negative of all the $H$ terms of
   Averaging (2) with the unused labels.
   Its bound is now $C_d M^{-1/20}$, by
   (4) of Projection and (7) here. Keep
   $-H_A$ as in (5). Every other term is
   again on $A\cup B$ with $B$ nonempty,
   satisfying the two properties by Averaging
   §1. In particular the scalar estimate was
   made with the entire product in place.
4. The number (5) multiplies the completed
   product on the complement. Its mesh
   replacement still costs the stated error
   by Averaging §4. It creates no new
   incident field.

Add the contributions on each enlarged set
in their original source order. At each step
the distinguished source occurs only once.
The errors discarded on a completed product
are estimates of expectations and are never
used as raw inputs. Every new pending term
contains strictly more original positions.
Only finitely many steps occur. No choice
for $A$ used an unused variable, so the
calculation on a sublist is the restriction
of the same calculation.

## 4. The two limits and centering

Fix any list and test. The preceding induction
gives the uncentered identity with the ordinary
completed products, their coefficients at
$d,N$, and error $C_{d,\Phi,W} M^{-1/20}$,
including (7) of Rows. Use multilinearity
in a fixed finite basis if a contact has
several components. For a general joint test
use the partition and Fourier argument of
Averaging §4 with all the finitely many
derivative requirements. Every operation
reads only derivatives and restrictions of
the original smooth tests. The supports
remain separated from $W$. Limits and
Translations therefore give the uncentered
identity with (7) on taking the two limits.
At each step invertibility of $P$ proves
uniqueness, since the contribution of every
proper incident set has already been fixed.
This proves independence of the detecting
tests. Linear operations on the ordered
inputs give multilinearity of the unique
coefficients, with the indicated signs on
permuting ordinary inputs. Alternatively
run the construction on basis fields and
extend by linearity. The exterior word need
never be used to choose a subtraction.

For $J=\varnothing$, the connected expectation
of $O(V)$ is zero beside the separated tests,
so $c_{\{0\},0}=0$ by §2. Only its actual mean
remains. Translation invariance makes it
a constant times the integral of the test.
This follows also by applying the identity
on the singleton with $W=1$. Subtract this
term on both sides. For the other $J$, change
each $O(c_{A,\beta})$ into $\overline O(c_{A,\beta})$
plus its mean times the identity. In even
parity the number $n_{A,\beta}$ of (2) is
$\widetilde n_{A,\beta}$ plus that mean per
unit integral, using zero when the field
is absent. No derivative on a remaining
argument has been dropped. This gives (1).
The convergence of the finite-mean
substitutions in $T_N$ follows from the
same joint estimates and convergence.
One may also center any other label by
the same scalar substitution. A constant
has no incident term, since it already
multiplies all products on the other
labels. This gives the restriction to the
centered family.

For any bounded $V_N\in\mathcal N_{d,N}$
converging in the order of Equations
Theorem 2 to $V$, take first
$\Phi=f\otimes\Phi_{\mathrm{ordinary}}$.
The left side of (1) is
the limit of the first and last terms
together on the right of Equations (18),
with its numerical mean removed from the
left. For a joint test use the same tensor Fourier
expansion, since the finite derivative bounds in
the proof of Equations (18) for the combined
error are uniform on norm-bounded factors.
The limiting left side does not
depend on the choice of these $V_N$.
The proof above used the actual ordinary
label $V$ with its finite field coordinates
and so applies also without making such
a choice. It determines (2) for the
combined expression. It gives no separate
limits for the bare variation and the
original divergent counterterms.

The form of (1) applies also with
several equations in $O_I$, in which
case it is an identity for any chosen
first one. The form of an iterated reduction
and the normalization of Ward actions are
additional questions. The argument does
not authorize varying through a measured
link or an elementary insertion at the
same point.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
