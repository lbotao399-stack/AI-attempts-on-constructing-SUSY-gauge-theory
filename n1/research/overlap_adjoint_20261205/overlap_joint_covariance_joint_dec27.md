# Covariance of the full physical source distributions with all contact terms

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
Use Selection (1)–(3) at almost every reference
coupling there, including zero vacuum energy
density $e=0$. For coincidences use the adjoint
Products. The November argument at (126.22)
on pp. 1038–1040 uses separation.

* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Kinetic readings §§1–4, (1)–(4)](overlap_joint_covariance_kinetic_dec27.md)
  **612c8fbb85fac94eef307cd577088132d65c9a2d**.
* [Motion §§1–4, (1)–(3)](overlap_joint_covariance_motion_dec27.md)
  **2abc5d845f10834a53ddbcb38f20336ddba59775**.
* [Evaluation §§1–4, (1)–(4)](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Grid halves §§1–4, (3)–(7)](overlap_joint_schedule_halves_dec26.md)
  **9488b30ffc1686bfc4ad72498be5cf0289237307**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Hierarchy review §3](overlap_schedule_review_claude_dec26.md)
  **3d19e0b78335123c5b99584c9952d0ee784074d5**.
* [Joint scope §§1–5](overlap_joint_schedule_scope_dec26.md)
  **156c5f6d570fb5506a0521694fd11b3a11244119**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Symmetry §§1–2, Theorems 1–4](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Orders (1)–(5)](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
* [Angular (1)–(3)](overlap_full_action_angular_dec26.md)
  **c8fba3ce8c9d555f1e94685377ab3d878ab79918**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.

## 1. Scope and source coordinates

On the physical hierarchy of Fixed limit §1
and Volume (3), with the scope of Evaluation
§1, keep every finite degree and dimension.
The one prescription on all these lists uses
the common $t(N)$ of Fixed limit §2, with
its original scalar change. In particular
the convergence with measured arguments
is the one accepted in Hierarchy review §3.
No evaluation at a different birth for
one sublist will be needed.

In the polynomial part of an ordered list
write $T$ for the completed product in
the original limiting coordinates of
Covariance. Use centered labels with
their identity terms included, and
multiplicities as in Orders §1, initially
one. The action with the diagonal terms
is as follows.

* First use $\widehat U$ of Orders (4),
  with the indicated splitting onto the
  representatives $U$ of the single-field
  quotient. Apply its whole partition
  formula. For a block $A$ of tops
  $\Delta_i$ the coefficient has output
  top plus normal order at most
  $$
         w_A=4+\sum_{\substack{i\in A\\\mathrm{labels}}}
                                      (\Delta_i-4) .                \tag{1}
  $$
  In particular a null singleton can
  have a nonzero incident term. Use the
  shuffle signs, scalar integrations
  and inherited multiplicities there.
* Pass to the coordinates of the
  covariant product $T^\circ=T\widehat Z$
  by $\widehat Z^{-1}$ of Covariance (5).
  Here $\widehat Z$ is the local partition
  map of Angular (2), fixed by the
  coefficient construction of Covariance
  (2)–(4). It acts identically on
  singletons. It and its inverse preserve
  (1) by Angular §3.
* For a proper rigid motion $g$ with
  specified spin lift $u$ use common
  translation and rotation of positions,
  pullback by the inverse on the test,
  and $D(u)$ of Symmetry Theorem 2 on
  the representatives as in Angular §1.
  Denote this action on lists by $g$.
  Use $\widehat Z$ to return to the
  original products.

Thus the polynomial substitution is
$$
                 \widehat Z\,g\,\widehat Z^{-1}\widehat U .         \tag{2}
$$
On a joint test the intermediate local maps
act in polynomial variables only. Simultaneously
perform Motion §1 on the measured slots and
their graph arguments, pulling back every
position **once**, also for tests with
dependence between the two sets of positions.
Denote this operation on the joint ordered
lists by $F\mapsto gF$. Bring polynomial
and measured slots into their respective
orders with the graded sign before applying
these rules. The local maps are even.
The result is a finite sum on finite lists.
The scalar output of a polynomial block
integrates its own variable, including any
dependence of the joint test on it.

**Theorem.** For all of these physical words
the limiting position distributions satisfy
$$
                   \boxed{\omega_\infty(gF)
                                      =\omega_\infty(F).}          \tag{3}
$$
There is one continuous action of translations
and $\operatorname{Spin}(4)$ on the limiting
presentation by representatives, with the
given spin action and contact law (2) on
the original sources. Each term on either
side is obtained from the same selected
hierarchy.

## 2. Intertwining and proof

For $\mathcal M$ the measured evaluation
of Evaluation (1) we have
$$
             \mathcal M(gF)
                =\widehat Z\,g\,\widehat Z^{-1}\widehat U
                                                \mathcal M F .     \tag{4}
$$
The equality is of polynomial inputs with
their transformed tests. Indeed the local
maps on the polynomial slots commute with
$\mathcal M$ by Evaluation §2. A mixed
dependence on positions is allowed here,
because derivatives in the polynomial
coordinates are taken with the measured
coordinates held fixed. For the rigid motion
itself, first use a tensor product of position
tests with a fixed Borel array on the graph.
By Motion §§1–3 the measured coefficient
tensor evaluated on the transformed
measurements is identical to its original
one. The only remaining movement is $g$
on the polynomial list. The shuffle signs
in (4) agree because the measured evaluation
is even on every surviving summand. Use
linearity and Evaluation (3) for the general
case. One can take as many position derivatives
there as are needed for the finitely many
normal orders in (1). For the row completions
use the same tail estimate of Motion §3
after each polynomial substitution.

The proof on original polynomial lists
uses Covariance (1), (5) and Translations
(1), with translation commuting through
the two constant-coefficient partition
maps. For the measured extension, Evaluation
(2) and (4) above give
$$
 \begin{aligned}
   \omega_\infty(gF)
      &=\omega_\infty^{\rm phys}
             (\widehat Z g\widehat Z^{-1}\widehat U\mathcal M F)\\
      &=\omega_\infty^{\rm phys}
             (\widehat Z \widehat Z^{-1}\widehat U\mathcal M F)\\
      &=\omega_\infty^{\rm phys}(\mathcal M F)
       =\omega_\infty(F).
 \end{aligned}                                                       \tag{5}
$$
The first step for the displaced argument
is justified by the actual finite-test
realizations of Motion and Evaluation §4
in Volume (3). The second is rotation
and translation invariance in the
$T^\circ$ coordinates. The third uses
Orders (4) with empty exterior. Thus
we never apply a polynomial rotation
theorem with a fixed, unrotated gauge
exterior. A polynomial mark at the same
position as a measured slot creates no
additional mixed rotation coefficient,
by the product of measures in Fixed limit
(1) and the joint test extension in Volume
§4. A term such as a derivative of a
mixed delta distribution cannot be
invisible on all the product tests with
arbitrary Borel graph multipliers, by
that same extension.

## 3. Consistency and mixing

On the representative lists $\widehat U$
is the identity. If $g,h$ are two motions
including their lifts, the polynomial part
of two successive substitutions in (2) is
$$
 \widehat Z g\widehat Z^{-1}\widehat U
 \widehat Z h\widehat Z^{-1}\widehat U
       =\widehat Z(gh)\widehat Z^{-1}\widehat U .
$$
The equality uses the multiplicities of
the merged lists. With the identity motion
the result is $\widehat U$, equal to the
original in completed pairings. On
representatives this is an actual group
action, and it descends also modulo
vanishing pairings with all disjoint
exterior groups. In fact transformations
factor on those groups by the diagonal
support of the polynomial maps and by
Motion §4. Use (3) on the union, then
the inverse on the exterior. The same
conclusion holds in the measured charts
of Evaluation §4 when their regions are
separated. No inverse of a projection
onto the separated quotient is used.
A list is reduced as a whole before using
(2), also when it contains equivalent
one-field descriptions differing at
contact.

The polynomial action is continuous at
every fixed order by the chain rule on
the finite maps and the test estimates
of Translations §3. For Schwartz tests
in the polynomial positions any scalar
integration can use additional rapid
decay in its common coordinate before
integration. Evaluation (3) and Motion
§3 supply the joint assertion. The
semidirect product law follows from
pullback and the composition just proved.
All sublist operations are the original
ones since each block map is fixed on
that block and restriction gives the
same coefficient prescription. A source
on separated groups keeps their order
with only the graded permutation sign.

In the single-field polynomial quotient,
Symmetry Theorem 3 gives the spin content
of the invariant jet polynomials of the
free vector multiplet modulo its free
equations, and identifies the infinitesimal
generators in the short-distance coordinates.
At finite physical normalization use $D(u)$
itself, including its mixing. On the
uncontracted spin coordinates of a measured
row use (1) of Motion before the invariant
color contraction. The spin lift over a
full turn acts by minus on a single
gluino, and by parity on the full list,
by Symmetry Theorem 2. The two clover
types carry the two-form representation,
with the cross terms forced by the other
four spatial measurements. The same
action includes rotations of a spatial
plane into a plane containing time.

In particular the fixed kinetic readings
of Kinetic (1)–(4) suffice in the following
sense. On this actual trajectory, the
entire limiting dependence on the choice
of axes is accounted for by (2), Motion
and movement of the external system.
An additional breaking contribution to
a limiting expectation would contradict
(5) on a test in this family. The proof
does not require an isotropic value
of each unsubtracted contact, equality
of the original and covariant bases, or
continuous rotations at fixed period.

## 4. Reflection at any plane

In the representative presentation,
let $\Theta_0$ be the coordinate reflection
at time zero with reversal and conjugation,
using the actual measured image. Given
an oriented affine plane $\Pi$ in four-space
take $g$ carrying the positive time half
to its positive half. Use
$\Theta_\Pi=g\Theta_0g^{-1}$ in this
presentation. On original labels transport
the polynomial coordinates as in (2)
and the measured ones by Motion §4.
This is independent of $g$ since the
stabilizer consists of tangential
translations and lifted spatial rotations,
which commute with the reflection by
Angular §1, Covariance §3 and Motion (3).
On coordinate planes it agrees in the
limiting pairings with the original
adjoint by the same references and
Offsets (4). In particular this
agreement concerns the full reflected
word even if there is no gap within it.

For a finite sum of physical words $P,Q$
supported strictly in the positive half
of $\Pi$, with the given common measuring
system, one has
$$
 \begin{aligned}
  \omega_\infty(\Theta_\Pi F)
       &=\overline{\omega_\infty(F)},\\
  \omega_\infty((\Theta_\Pi P)Q)
       &=\omega_\infty^{\rm phys}
                  ((\Theta_\Pi\mathcal M P)\mathcal M Q),\\
  \omega_\infty((\Theta_\Pi P)P)&\ge0 .                             \tag{6}
 \end{aligned}
$$
The first line holds without a support
condition by (3) and the coordinate adjoint.
For the second, the measured parts of
the two sides are disjoint with a strict
gap, even if the common grid is tilted
with respect to $\Pi$. Use Evaluation
§§3–4 and (4) above. The polynomial
partition maps have no block crossing
the gap. The last line follows by applying
$g^{-1}$ to the polynomial form and
using Translations (9)–(10) or the
isometry of Covariance §4. This proves
nonnegativity for both parities with all
within-half contacts. For an oblique
plane (6) uses the represented limiting
experiments of Evaluation, without a
claim of a microscopic mirror symmetry
across such a plane.

The derivation of (3) and (6) uses
Euclidean estimates on the selected
hierarchy. In particular the outer
stress estimate in Covariance uses
Outer (4). Outer §§1–3 constructs
positive forms from the Euclidean
inequalities and proves that estimate
using the already proved bounds on
the old current sublist. It assumes
neither density of that sublist in
the enlarged form nor a spacetime
reconstruction theorem for the joint
hierarchy. Internal readings of a fixed
auxiliary mesh are unchanged as data
of Volume (3) with the conditions of
Grid halves. No continuous displacement
of that mesh is inferred.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
