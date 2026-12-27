# Translations and the algebra of enclosing surfaces in every dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E12.2, E14.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **8fe34ccf818e7750409273e3bd343a27caa83c1f**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7, pp. 954–955,
for one ordered product with the support margins below.
Retain the hypotheses of the following adjoint results.

* [Selection (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Older (10), (13), (14) and Corollary 3](overlap_schedule_older_fields_dec26.md)
  **9619a59c52f07cfea9d24405b46bfa1a675e0575**.
* [Generation (1) and Theorem 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Short §1 and Theorem 3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Translations (1)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits §§1, 4 and (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Line §§1–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Projection (7), (11)](overlap_higher_projection_dec26.md)
  **b10f9f6848ef295404d57761261cc4d8e24e401d**.
* [Higher action (1), (15)](overlap_higher_action_dec26.md)
  **291da9587c301e16e86a6a5c23bbd411f8a86413**.
* [Lower generation (1)–(2)](overlap_cubic_generation_dec26.md)
  **24f73b8d3d96abf7bcd961073323e04b9f25583e**.
* [Angular action (1)–(4)](overlap_cubic_rotations_dec26.md)
  **761076e776bd379ccd248d98130a9c9072e2fe91**.
* [Algebra (5), (15)–(18)](overlap_supercharge_algebra_dec25.md)
  **5d6e73239bb2937d3225e85794f27910c7446791**.
* [Charges (6)–(8)](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.

## 1. Fields and spectators

Use the four-space functional $\omega=\omega_2$ of
Selection. It has massless adjoint Majorana overlap,
four-axis antiperiodic spin, periodic SU(2) links,
trivial center background and the original vacuum
with all saturated terms. Use only separated words of
local polynomial fields, including the identity, in
this argument. The test profiles are compact smooth.
For the coordinates $V$ of Short §1 and profile $g$
let $\overline O(V;g)$ be $O(V;g)$ minus its expectation,
keeping all derivative coordinates. Use the quotient
of $\mathcal V_w$ by the kernel of all the maps
$$
                 V\longmapsto \omega(\overline O(V;g) W)            \tag{1}
$$
where the word $W$ is supported away from $g$.
The top $w$ is an integer in even parity and a
half-odd integer in odd parity. The bar on a current
or charge denotes the other chirality. Pass from
coordinates with different reference levels using
Short (3)–(4). This embeds the spaces of lower top
of the same parity in the larger quotient, since the
tests in (1) are identical. Every space at a fixed
top is finite dimensional.

By **low** fields here we mean the fields of
dimension at most $9/2$ in Older. Use the images
$rJ,r\bar J,r\Theta^1$ of Older Corollary 3,
written $J,\bar J,\Theta$. They are centered. Use the
charge and stress normalization of Higher action,
including the factor $a>0$ of Algebra (17).
The normalized version obtained by scaling the two
currents together is fixed by Charges. As in Older,
keep the images of the actual older operators, with
all their one-position coordinates.

The following extension of the spectator rule
will be used.

* In (1) low words $W$ suffice to separate points,
  also for an arbitrary higher $V$.
* A linear identity among a fixed finite list of
  separated insertions, valid with every low exterior
  spectator, holds with all exterior spectators if
  the same spectator word is used throughout.

Indeed translate the entire configuration into
the positive half-space. The profiles of the fixed
insertions are translated as given, also when they
contain a coordinate multiplier. Place a higher
spectator in a neighborhood with positive distance
from all remaining supports, and apply Generation
Theorem 2(a) to it simultaneously beside these finitely
many other words. In each term move that spectator
to the front with its graded sign. The approximating
sum can have the prescribed parity. To see this,
take homogeneous remaining words, project the error
to the corresponding parity and use orthogonality
in the reflected form. The scalar error in the
identity is bounded by the sum of the class errors
times the fixed absolute coefficients, by pairing
with the unit vacuum. The substitution can be made
one spectator at a time, choosing the next accuracy
after all earlier finite combinations are fixed.
On translating back this proves both assertions.
In particular a low direction that vanishes against
all low tests already vanishes in (1).

## 2. Enclosing a set of labels

For a product $E$ supported away from a word $W$,
let $f$ be one in a neighborhood of its support with
compact support disjoint from $W$. Write $\mathsf q_\alpha$,
$\bar{\mathsf q}_{\dot\alpha}$ and $\mathsf p_\nu$ for
putting at the left of $E$ respectively
$$
 \sum_{\substack{\mu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
       J_{\mu\alpha}(\partial_\mu f),\qquad
 \sum_{\substack{\mu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
       \bar J_{\mu\dot\alpha}(\partial_\mu f),\qquad
 \sum_{\substack{\mu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
       \Theta_{\mu\nu}(\partial_\mu f).                            \tag{2}
$$
Here $\alpha,\dot\alpha$ are the fixed spinor
components of the two chiralities and $\nu$ is the
translation direction. Use $\mathsf M_{\rho\sigma}$
for the angular action with different axes $\rho,\sigma$,
inserting
$$
 \sum_{\substack{\mu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
 \left(\Theta_{\mu\sigma}(x_\rho\partial_\mu f)
       -\Theta_{\mu\rho}(x_\sigma\partial_\mu f)\right),             \tag{3}
$$
where $x$ denotes the stress position.
Derivatives of $f$ are supported away from the
marks on both sides. Every selected enclosing
profile is smooth.

The following identities hold with any such word.

1. The divergence of each current and of the
   symmetric stress vanishes off all the marks.
   All four enclosing operations are independent
   of the choice of $f$.
2. Each acts by the graded sum of the individual
   enclosures. In expectation the enclosure of
   the whole word gives zero.

For the first assertion use the low conservation
identities of Higher action §5 via Older (10),
then §1. For (3) apply stress conservation to
$x_\rho h$ and $x_\sigma h$ with $h$ the difference
of two choices. The two remaining terms cancel by
symmetry. For the second assertion choose disjoint
plateaux for the labels and add them. An odd
insertion crossing preceding factors acquires their
parity sign. The zero on an entire word for low
labels follows from Projection (7), (11), deforming
the enclosing surface to the large radial one
before taking its limit. Apply Older (10).
For a fixed $f$ now replace all higher labels
inside its plateau as in §1, keeping the shell
unchanged and using neighborhoods strictly inside.
This passes an identity equal to zero directly
at fixed $f$. It does not exchange a radius limit
with approximation of the labels.

For the action on a single low field with any
higher spectators, Older Corollary 3(c) and
Higher action (1) give the single-field odd
actions through top four. The angular action
through top $9/2$ is Angular action (3) via
Older (10), with all one-position derivatives
included. In each case the difference vanishes
on low words, and §1 gives the required equality.
These assertions include the quotient relations.
The lower identifications preserve the filtration
since Older Theorem 2(c) identifies the two lowest
spaces and their derivatives, and the remaining
top in each parity is the full low space.

## 3. Translation of an arbitrary field

For every dimension and every exterior word $W$,
$$
 \boxed{\omega\big((\mathsf p_\nu\overline O(V;g)) W\big)
                    =-\omega\big(\overline O(V;\partial_\nu g) W\big).}
                                                                    \tag{4}
$$
For low fields against low words this is Older
(14). For one low field surrounded by a fixed
shell, §1 passes that result to all other fields.
In particular $\mathsf p_\nu$ acts as the
distributional derivative on a product of low
fields inside a given plateau, against arbitrary
exterior words, by §2.

For a general product $E$ let $D_\nu E$ denote
the sum over its positions of replacing the
corresponding test by its derivative in direction
$\nu$, with $D_\nu 1=0$. This operation on tests
has no minus sign. Translation invariance and
the four-space seminorm in Limits §§1, 4, (8),
as extended in Short §1, give
$$
          \omega((D_\nu E)W)=-\omega(E D_\nu W).                     \tag{5}
$$
In a common positive half-space approximate
$A=\overline O(V;g)$ by low combinations $E_l$
inside the plateau of $f$, using Generation
Theorem 2(a) simultaneously with the following
fixed additional words. Take the stress shell
times $W$, every term of $D_\nu W$ and the
unit, allowing the mean subtraction as a scalar.
For each $l$ the already proved identities give
$$
     \omega((\mathsf p_\nu E_l)W)
            =-\omega((D_\nu E_l)W)
            =\omega(E_l D_\nu W).
$$
The first and last expressions pass to the limit
by exactly the selected class estimates against
the vacuum. Equation (5) with $E=A$ gives (4).
For $W=1$ the same proof uses the zero derivative
of the empty word. Translating back removes the
positive-time restriction. No derivative of the
approximating sequence was bounded or taken to
the limit. In particular (4) and the derivation
rule give the translation identity for every
separated product.

## 4. Two disjoint current shells

In all separated exterior pairings, including
with arbitrary fields inside the shells, we have
$$
 \boxed{\begin{aligned}
      \{\mathsf q_\alpha,\mathsf q_\beta\}E
       &=\{\bar{\mathsf q}_{\dot\alpha},
                      \bar{\mathsf q}_{\dot\beta}\}E=0,\\
      \{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}\}E
       &=-a\sum_{\substack{\nu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
                 t^\nu_{\alpha\dot\alpha}D_\nu E .
 \end{aligned}}                                                     \tag{6}
$$
Here the braces add the two orders of enclosing
operations, and $t^\nu_{\alpha\dot\alpha}$ are
the vector matrices of Algebra (17).

Choose the inner profile $f_2$ one near $E$
and supported strictly inside the plateau of
$f$ in (2). Choose $f_1$ one near the support
of $f$, with support still away from $W$.
The difference $f_1-f_2$ is one near the
middle shell and vanishes near $E$ and $W$.
Use the low action in §2 on $J$ with this
difference. Suppress only the indicated
Euclidean contractions and spin components.
The two contributions at the left of $E$ are
$$
 \begin{aligned}
   \bar J(\partial f_1) J(\partial f)
                    -\bar J(\partial f_2)J(\partial f)
    &=\bar J(\partial f_1)J(\partial f)
                         + J(\partial f)\bar J(\partial f_2).
 \end{aligned}
$$
This is the mixed bracket in (6). No current
has crossed $E$. The transformed current is
the image of Algebra (17), namely $a$ times
the indicated vector contraction of
$\Theta+\mathcal C^1/2+\varsigma\mathcal C^3/4$.
Here $\varsigma$ is the orientation sign there
and the last two tensors are improvements of
Algebra (5). Their divergence is zero by
antisymmetry against the Hessian of $f$.
The stress contribution is (4) summed over
the factors. The same chirality uses instead
the improvement in the proof of Algebra (15)
and the reflected calculation. This proves
(6). The coefficient is the normalization of
the original physical action even when every
field enclosed has dimension greater than five.

These are separated surface identities. They
do not by themselves exhibit either odd
operation on a higher single field as a
single local field. They do not assert a
coinciding-current formula or an exchange of
unbounded operators.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
