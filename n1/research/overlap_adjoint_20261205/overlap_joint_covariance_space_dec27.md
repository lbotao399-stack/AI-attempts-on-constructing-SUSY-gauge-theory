# The physical reflection space and spacetime action of the joint hierarchy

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
* [Fixed limit §§1–5, (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Offsets §§1–4, (4)](overlap_joint_schedule_offsets_dec26.md)
  **bcf777ee69429c05a9095ee8a59b8b2eb6ab1b1b**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Evaluation §§1–4, (1)–(4)](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.
* [Joint covariance §§1–4, (1)–(6)](overlap_joint_covariance_joint_dec27.md)
  **9fa47ef5e44830ca1cd6a6b248637c0a923896e0**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Lorentz §§1–4](overlap_full_action_lorentz_dec26.md)
  **3e5bd0792d09db3db8eb099817aa2d5e602147a3**.
* [Spacetime §§1–4, (1)–(6)](overlap_full_action_spacetime_dec26.md)
  **96ff6408c49d9aea6939e35f77c443f345327355**.
* [Generation §1, Theorems 1–2 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Density §§1–4](overlap_diagonal_density_local_dec26.md)
  **35515869cc1bde938293cc00fcd9a11ad9090df2**.
* [Slab (1)–(5)](overlap_diagonal_density_slab_dec26.md)
  **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**.
* [Operators §§1, 3–7, (1)–(10), (19), (24)–(28)](overlap_schedule_operators_dec26.md)
  **5fdc4007b02847b5bae766d53876d553a19fee4e**.

## 1. The whole reflection form

Use precisely the physical lists of Joint
covariance and the compact positive words
there. This proof is the reconstruction
implication on their four-space limit.
It does not infer the separate preservation
of the fixed-period interaction witness
from the existence of the reconstruction.

Take time zero as plane. Use the corrected
physical reflection $\Theta$ of Offsets (4).
The class of a positive word $P$ for the
joint form is denoted by $[P]_{\rm joint}$.
Its scalar product with the class of $Q$
is $\omega_\infty((\Theta P)Q)$. Divide
by the zero seminorm and complete. Denote
by $\mathcal H$ the polynomial completion
of Outer (1) and by $[\,\cdot\,]$ its classes
in the original product coordinates. For
$\mathcal M$ of Evaluation,
$$
 \begin{aligned}
  \langle[P]_{\rm joint},[Q]_{\rm joint}\rangle
        &=\langle[\mathcal M P],[\mathcal M Q]\rangle,\\
  [P]_{\rm joint}&\longmapsto [\mathcal M P] .
 \end{aligned}                                                       \tag{1}
$$
The first line follows from Offsets (4),
or Joint covariance (6). The second is
a well-defined isometry on the quotient,
onto after completion since $\mathcal M$
fixes every positive polynomial input.
In particular the null space is precisely
the inverse image of the polynomial null
space. Under this identification the
vacuum $\Omega=[1]$ has norm one.
A word made of measurements alone has
class $\omega_\infty(P)\Omega$, including
the zero class for an odd measured word.
The evaluation on a product in one half
is still the full measured coefficient.

The same proof works at any oriented
plane by Joint covariance (6). Moving
one plane to another identifies the two
forms by an onto isometry using all the
source transformations there. The inverse
uses the opposite motion, with the
reduction of original lists in Joint
covariance §3 acting as the identity
in the pairings. These are physical
forms. Conditional observations of the
integration history on a fixed mesh
are not added to the physical space.

## 2. Translations, spectrum and Lorentz transformations

In (1) write $T_v$ for translation by a
four-vector $v$ of the whole word and its
measuring system. It preserves the plane
for tangential $v$ and maps the open
positive half into itself for nonnegative
time component. By Joint covariance (4)
and the equivalence of the reduction
in the polynomial pairings,
$$
      [\mathcal M(T_v P)]=[T_v(\mathcal M P)] .                     \tag{2}
$$
Thus one may express the output class by
the polynomial word on the right, even
when the translated sampling frame is
different. For $s\ge0$, time unit vector
$e_4$ and spatial displacement $\mathbf y$,
the induced action is
$$
            [T_{s e_4+\mathbf y}P]_{\rm joint}
               \longleftrightarrow
       e^{-sH-\mathrm i\mathbf y\cdot\mathbf P}[\mathcal M P],        \tag{3}
$$
where $H,\mathbf P$ are the commuting
generators of Outer §1. In particular
null vectors translate to null vectors
and the actions extend strongly continuously.
For a test with a strict positive time
margin the class is a positive heat
translate by (2). Hence it lies in the
domain of every power of $H$. Tangential
translations give unitaries. Formula (3)
uses no continuity of individually moved
holonomies in a probability norm.

The joint spectral measure is supported
in $H\ge|\mathbf P|$ by Positive energy
(4) on the **whole** polynomial completion.
There is another verification on exactly
that space. Apply Density (1) to each
$\mathcal M P$ with empty exterior.
Its corollary identifies the closed span
with the old current subspace of Outer
§2, which reduces translations and has
the bound by Selection §2. The approximation
can be made in every fixed energy graph
norm. Thus no supplementary joint states
are omitted by the second argument.

For a spatial rotation $u$, (1) transports
the unitary action of Lorentz §1, in the
$T^\circ$ coordinates of Covariance (5),
to the joint action of $u$ on the positive
lists. For a time-space rotation $R_t$
in a fixed spatial unit direction $\mathbf n$,
let $K_{\mathbf n}$ be the self-adjoint
boost generator of Lorentz §4. A fixed
compact positive word and its images for
small real $t$ stay in a common positive
cone as there. Its evaluated test has
no larger support. The same is true
after all the polynomial substitutions.
Lorentz (5) and Joint covariance (4)
therefore give
$$
   [\mathcal M(R_t P)]=e^{-tK_{\mathbf n}}[\mathcal M P],
      \qquad |t|\ \text{sufficiently small}.                        \tag{4}
$$
This is an equality on the given vectors,
with the spectral exponential defined
by the strip estimate of Lorentz §§2–4.
The radius need not be uniform over every
compact set and list. In particular no
analyticity of a Borel graph functional
is needed.

Continuing as in Spacetime (1)–(2)
gives the boost $U_\beta=e^{\mathrm i\beta
K_{\mathbf n}}$ at rapidity $\beta$.
With $P_\parallel=\mathbf n\cdot\mathbf P$
and $\mathbf P_\perp$ the orthogonal part,
$$
 \begin{aligned}
 U_\beta H U_\beta^{-1}
     &=H\cosh\beta-P_\parallel\sinh\beta,\\
 U_\beta P_\parallel U_\beta^{-1}
     &=P_\parallel\cosh\beta-H\sinh\beta,\qquad
 U_\beta\mathbf P_\perp U_\beta^{-1}=\mathbf P_\perp .
 \end{aligned}                                                       \tag{5}
$$
All these operators are on the one space
of (1). Spacetime §1 gives the group law
with translations
$e^{\mathrm i(tH-\mathbf x\cdot\mathbf P)}$
for real time $t$ and spatial vector
$\mathbf x$. The resulting representation
of the universal cover of the proper
orthochronous Poincaré group is strongly
continuous, unitary and fixes $\Omega$.

## 3. The insertion of an arbitrary positive slab

Let a joint word $E$ have all physical
supports in the open slab $0<x_4<\tau$,
including its measured arguments.
Every support is compact there. Under
(1) define its operator by the polynomial
slab operator $\mathbf O$ of Slab §2.
For every compact positive word $P$ it
satisfies
$$
 \boxed{\quad
    [E\,T_{\tau e_4}P]_{\rm joint}
      \longleftrightarrow
        \mathbf O(\mathcal M E,\tau)[\mathcal M P].\quad}           \tag{6}
$$
Indeed the effective supports have a
strict time gap, so the left side has
the simultaneous realization of Evaluation
§4. By (4) of that note and (2) here its
image is $[(\mathcal M E)\,T_{\tau e_4}
(\mathcal M P)]$. This is (6) by Positive
energy §4. In using (2) inside this product
one can either keep translations in the
original coordinates or use Orders as in
Joint covariance §3, since no polynomial
block meets both groups. This argument
defines the action also on superpositions
of positive words by linearity on the
right of (6). Its definition is independent
of representatives in the **input state**.

For fixed support and labels Slab (2)
and Evaluation (3) give a bound on the
operator norm by a finite joint seminorm,
including the row budgets. If $u>0$ is
strictly less than both time margins,
the exact formula is
$$
 \mathbf O(\mathcal M E,\tau)
   =e^{-uH}\mathbf O(T_{-u e_4}\mathcal M E,\tau-2u)e^{-uH}.         \tag{7}
$$
This is Slab (3). Arbitrary fixed powers
of $1+H$ on the two ends of the operator
are allowed by the same bound times
the norms of the corresponding powers
against the heat factors. Its adjoint is
the operator for $\Theta(T_{-\tau e_4}E)$
by Evaluation §4, (2) and the adjoint
calculation in Positive energy §4.
Reversal already includes the odd order.
Consecutive slabs compose by (6) with
their actual time translations. Within
one slab use the full joint prescription.
For example the operator of measurements
alone is $\omega_\infty(E)e^{-\tau H}$.
Replacing it by the product of the operators
of individual measurements on the same
support can give a different answer.

Taking $P=1$ in (6) gives the class of
every positive compact word by choosing
$\tau$ above all its times. Thus the
representation with these Euclidean
insertions is cyclic. The construction
does not make each null **vector** a
zero insertion at overlapping support.

## 4. Cyclic local fields and the role of contact terms

By the corollary of Density the space
in (1) equals the space generated by
separated polynomial words, with the
same translations. The spin and boost
actions agree there by (4) and Lorentz
(5), or by agreement on the dense old
current subspace of Selection §2. Hence
Operators Theorems 1–3 apply on this
whole space. In the notation there
$\mathcal D_\infty$ is the intersection
of the domains of all nonnegative
integer powers of $H$. The real-time
field $\varphi_V(h)$ of a polynomial
single-field class $V$ smeared with the
Schwartz test $h$ preserves this domain.
Its adjoint there contains the field
of the reflected label on $\bar h$.
The real-time group acts by (6) of
Operators, and spacelike separated
fields graded commute. The polynomial
vacuum distributions are tempered and
have the forward spectral condition.
In particular the compactly smeared
local polynomial algebra on $\Omega$
is dense even in each fixed energy graph
norm, by Operators Theorem 3(c).

This identification reproduces the
original Euclidean distributions in
their stated regimes. On strictly time
ordered separated polynomials use
Operators (2), (24)–(28) and the
vacuum heat law. On disjoint joint
groups first apply Evaluation (4).
For a single time interval with arbitrary
internal coincidences use (6), including
the limiting contact prescription before
interpreting it as an operator. On a
general compact test (2) of Evaluation
keeps the same original polynomial
contact extension. These distinctions
are necessary. A pair of measured point
labels can have a nonzero distribution
supported on coincidence while each
separate odd label has zero class.
Such a distribution is extra Euclidean
contact data. It is not recovered by
analytic continuation of a nonzero
separated two-point function. No extra
propagating gluino or point field is
assigned to a fixed path or a sampling
cell by this construction.

The analytic conclusions use only
the given four-space selection, never
a finite-volume Minkowski theory.
They imply neither a unique invariant
vector on the unreduced vacuum mixture
nor a strict gap above its invariant
subspace.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
