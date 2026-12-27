# Measured evaluation on arbitrary compact joint tests and disjoint regions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Motion §§1–4, (1)–(3)](overlap_joint_covariance_motion_dec27.md)
  **2abc5d845f10834a53ddbcb38f20336ddba59775**.
* [Measured columns §§1–4, (1)–(3)](overlap_joint_covariance_local_dec27.md)
  **f313563a52e2686f529c1ac126859c21336d48d8**.
* [Graph §§1–4, (1)](overlap_joint_covariance_graph_dec27.md)
  **94b7a370eb5b569bb98d6f5b590e25df6b9037e5**.
* [Cells §§1–4, (1)–(5)](overlap_joint_covariance_cells_dec27.md)
  **c97997802f0e42f8f3f861d6c1ad1acb042ef834**.
* [Births §§1–4, (1)–(4)](overlap_joint_covariance_births_dec27.md)
  **0b341b33655da0de457fce1398ceb32b869fe49e**.
* [Table §§1–4, (1)–(3)](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Grid halves §§1–4, (3)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Joint scope §§1–5](overlap_joint_schedule_scope_dec26.md)
  **156c5f6d570fb5506a0521694fd11b3a11244119**.
* [Hierarchy review §3](overlap_schedule_review_claude_dec26.md)
  **3d19e0b78335123c5b99584c9952d0ee784074d5**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.

## 1. A map on joint tests

Use the physical domain of Joint scope §§1
and 5 and Hierarchy review §3. The birth
of a local polynomial mark in any list is
the same retained level $t(N)$ of Fixed
limit §2, including when the measured
list is empty. Its polynomial marginal is
the microscopic limit. All limits of
Volume use the common choice in Selection.
The integration history with its own mesh
and read margins is available separately
in Volume (3). The physical words below
make no observation of it.

Use $\mathcal M$ for the operation of Grid
halves §3 at infinite volume without a
restriction to a half. For a physical word
$F$ keep its ordered polynomial list,
its labels and its variables $x$. Collect
its measured factors in their order on
the left, with the sign of that graded
permutation. Evaluate these by the finite
coefficient measure $\mathfrak m_{I,\infty}$
of Volume on the named graph $W_0$, for
measured coordinate list $I$ including
gauge averages. Use field order as in
Fixed limit §4. Integrate also the Borel
dependence of every coefficient on this
same graph. At this step $x$ is held fixed,
including all of its diagonals.

Concretely for a product test with polynomial
part $\Phi(x)$ and graph coefficient $Y_I$
after measured coordinate expansion, the
output on these polynomial labels is
$$
       \sum_{\substack{I\\\mathrm{coordinate\ lists}}}
             \pm\Phi(x)\int Y_I(W_0)\,
                                 \mathfrak m_{I,\infty}(dW_0) .      \tag{1}
$$
Each sign includes exactly the conversions
specified above. The profiles of measured
tags are included in the coefficient measure.
With no polynomial variables the result
is a multiple of the identity. With no
measured data the operation is the identity.
In particular it preserves parity, since an
odd measured list gives zero. Keep the
completed polynomial product of Translations
on the resulting test. We identify such a
product with its input when writing a
functional on words.

Write $\omega_\infty$ for Volume (3)
and $\omega_\infty^{\rm phys}$ for its
corrected polynomial part, as in Offsets.
We prove
$$
 \boxed{\displaystyle
              \omega_\infty(F)
                    =\omega_\infty^{\rm phys}(\mathcal M F).}        \tag{2}
$$
This is Volume (3) on the product tests.
All contacts of Products, the original
scalar correction and all the measured
contacts are included. In particular (2)
does not substitute a one-point measured
mean for each individual measured row.

## 2. Joint test estimates and support

For joint smooth tests on product charts
of Volume §4 define (1) by expansion in
the **measured position variables only**.
Use smooth cutoffs as there. If there are
$q$ such positions and $k$ is a nonnegative
order in the polynomial positions, take up
to $k$ derivatives in the latter before
the measured evaluation. In the fixed
boxes an explicit sufficient estimate for
the resulting profile is
$$
 \|\mathcal M F\|_{C^k}
 \ \le\
 C \sup_{W_0}\|\Phi(W_0;\cdot)\|_{C^{k+(m+4)q+2}} ,                \tag{3}
$$
where $\Phi$ is now the joint profile,
$m$ is the separate order of Volume (2)
and fixed finite row budgets and coordinate
sums are included in $C$. For $q=0$ use
just $k$. For $q>0$ integration by parts
bounds the measured Fourier coefficient
and its $k$ derivatives by a constant
times the displayed test cost times
$(1+|n|)^{-(m+4)q-2}$ at frequency
$n\in\mathbb Z^{4q}$. Multiply by the
separate mode costs at most
$C(1+|n|)^{mq}$ in Volume (1). The
series is absolutely summable in $C^k$.
This proves (3) including smooth
differentiation under the measured
coefficient and all $k$ at once. For
unit bounded Borel coordinates use the
variation bound directly. For a smooth
argument within a fixed cell use its
chart before the frequency expansion.
A separate Lipschitz measured profile
can equally be retained as a fixed row
in (1). The row completions of Motion §3
use this same bound for each discarded
tail with its additional norm factor.

The pointwise evaluation uses only the
section of the original test at $x$.
In particular the support of the result
is contained in the projection of the
original compact support on the remaining
variables. Equivalently use smaller product
charts in the support neighborhoods and
their partitions of unity. Equality of
the results on overlapping charts follows
from the absolute estimate or directly
from (1) by density. Completeness here
uses all $k$ for smooth joint tests.
The same argument with extra weights
in the polynomial positions gives the
Schwartz assertion there when the measured
region remains fixed.

For a finite number of tensor modes (2)
holds at once. Use (3) up to the finite
polynomial order of Translations §3 and
the full joint test estimate Volume (4).
This gives (2) on every such test. It also
proves that local operations on the
polynomial tests by differentiation,
restriction to diagonals, permutations
and integration in compact scalar variables
can be performed before or after measured
evaluation. For a restriction, for example,
evaluate the same measured section at
the diagonal value of $x$. For an integral
use the absolute convergence above and
Fubini. A parity-preserving substitution
on any ordered cluster of polynomial
labels keeps its shuffle signs, because
that output has the total input parity
of its cluster. These assertions concern
operations on polynomial positions. They
do not merge a measured position into
a polynomial label.

## 3. Separation of measured regions

Suppose first that the measured data of
several groups are in compact regions
at positive distances from one another.
Include every effective argument in its
region, in particular all supporting cells,
the paths to their corners, fixed stencils,
rays to anchors and gauge arguments.
No separation of polynomial positions is
needed for the calculation of $\mathcal M$.
For products of group tests,
$$
       \boxed{\quad
        \mathcal M(F_1\cdots F_j)
            =(\mathcal M F_1)\cdots(\mathcal M F_j).\quad}          \tag{4}
$$
On the right use the **joint** polynomial
prescription on the entire remaining list,
whether or not its positions coincide.
A coefficient jointly Borel in the several
graphs uses the product measured integral
under that coefficient. This version
does not require separation of the Borel
function into a sum of products.

Indeed the mixed forms and ordinary birth
forms of Motion §2 are zero between
the groups. They need a common integration
position, including for coincident anchors.
The positive-width connectors of the
nonzero entries remain inside their own
cells. Distinct regions cannot use a
common interval in Graph. Subdivision
with or without further unused edges
gives the same product marginal there.
Shrinking gauge averages become their
specified numbers. Thus the ordered
exponential on the union is a product
in disjoint sets of measured labels,
with independent Haar arguments. An
odd measured block in any group forces
zero. Otherwise the measured blocks
are even, and grouping gives exactly
the individual signs of (1). Apply
Fubini to the finite variation measures
and pass to the completions by §2. This
proves (4). In the case of a reflection
gap with real coordinate offset it also
follows from the two-group calculation
of Offsets §4.

## 4. Separate frames across a gap

The calculation of §3 remains valid if
the several **disjoint** measured groups
use different rigid images of the one
system. Here is a simultaneous realization
in the original tests. It is useful for
reflecting a given system about a plane
not parallel to one of its faces.

* Use the representations of Motion at
  one common refinement $l$ for all those
  regions, including their graph edges,
  both kinds of means and all noise terms.
  For a reflected image take the reflected
  incidence prescription, spin test and
  scalar conjugations of Motion §4. The
  corner after reflection need not be the
  lower corner in laboratory coordinates.
  Within the reflected frame the original
  paths still use the original ternary
  order. One may first use a coordinate
  reflection and then a proper motion.
  Express local columns in the original
  measured rows using the plane and
  orthogonal residual coordinates of
  Motion §4. A reflected shrinking gauge
  stencil has the same conjugate expectation
  by Grid halves §1.
* For large $l$ the extra paths and
  small cells with their frames stay
  in disjoint open neighborhoods. The
  original grid cells used for the
  differences of Births can thus be
  chosen distinct across the regions.
  The extra ray anchors are distinct
  across them. True rays and graph arguments
  stay in their indicated neighborhoods.
  At fixed $l$ this is one finite expression
  on the common original system. Within
  each neighborhood take all the required
  products together. The measured rows
  at shrinking widths use their original
  prescription on the transported point
  profiles. There are no common positions
  between different regions.
* Use Volume (3) on this finite expression
  with **all** the polynomial marks. The
  preceding calculation of (4) applies
  at this stage, since the representatives
  are original tests. Within each region
  apply Motion §§2–3, with its separate
  frame cancellations and projection of
  the graph law. Telescope the resulting
  product measures. For a fixed finite
  original list their limiting variations
  are bounded independently of $l$ and
  each error goes to zero in variation
  on the named arguments. The sum over
  the finite list of regions therefore
  has vanishing error uniformly against
  bounded joint arrays. Finish by (3) and
  the tail bounds of Motion §3.

Consequently (2) and (4) hold on these
disjoint images. Their restriction to one
system agrees with the original result
by Motion and §3. For any admissible
product on one side of a plane, the
measured integral on its complete image
is the conjugate integral with reversal,
by Motion (3) and §4 there. In particular
it is immaterial which proper motion
is used to express a given plane and
its reflected frame in coordinate form.
The spin lift is conjugated on both sides
of the reflection, so its two possible
central signs cancel.

No formula for independent motions of
two **overlapping** sampling systems is
asserted. Equation (4) need not hold when
the measured groups touch. Even two
individual rows with zero measured means
can have the nonzero contact of Measured
columns (1) in their product.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
