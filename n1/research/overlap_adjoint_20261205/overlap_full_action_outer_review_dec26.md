# Scientific review of the outer surfaces on completed polynomial products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08,
D12, E11, E12.2, E13.2, E14.2, E15.2, E16.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I previously reviewed
Selection, Return, Fields, Averaging and Contacts.

**ACCEPT [Outer §§1–4](overlap_full_action_outer_dec26.md)**
at **f6e016a76ac6be44a09e20404bb25294e8abe6dc** with its
stated inputs. All thirteen local references match disk and
**2d17f1c7473542cb4ff8a8a6c14e3f0612865ece**. Ten also match
main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**. The
three additional inputs are
[Selection](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**,
[Flux](overlap_full_action_flux_dec26.md)
**9316e4b64ba9e0dbcae94c8efed73b8657c4bad3** and
[Contacts](overlap_full_action_contacts_dec26.md)
**8bfeb1bac0f827d795692e19a75b7237e6197959**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The distinct-site
separation in (126.22) leaves the coincident bounds here
dependent on the cited adjoint extensions.

## 1. Reflection and the subspace

Use the ordered polynomial products of Contacts in the
selected massless adjoint theory, with the single vacuum
and $e=0$. [Translations (9)–(10)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
applies to joint tests with arbitrary internal contacts.
Strict half-space supports exclude cross-plane subtractions.
For the opposite orientation use the proper signed axis
action. A spinor carries $C\gamma_a$ and conjugation,
where $C$ is the charge matrix. Reversing the normal
negates this matrix. Reversal of the ordered factors,
including the reversal within each label in Reflection
(13), occurs twice. The two reflections with the same
normal give the identity. With opposite normals they
give $(-1)^{|W|}$. Exchanging perpendicular reflections
gives the same parity factor, so their products on even
words give the commuting involutions required for the
character decomposition. The signs are independent
of whether two profile values coincide.

The bound of Limits §5 and Translations §3 is uniform
on arbitrary translates of fixed boxes. Thus the
iteration in §1 is valid even at unbounded $2^j t$.
For a null input its first inequality gives zero
directly. Positive heat time can then be halved on
the quotient. Compact test differentiation in the
joint seminorm proves the asserted domains.

[Cone §1](overlap_forward_cone_dec26.md)
**d62c681a43badce702f3eccd0bf1cf00f0b3b70a**
uses **centered** multiplet fields. Under
[Older (10), (14)](overlap_schedule_older_fields_dec26.md)
**9619a59c52f07cfea9d24405b46bfa1a675e0575**
these are transported as centered insertions with
the unit fixed. This suffices for the reflected norms
of separated old words. There is no need for equality
of uncentered subtraction constants or of the two
mixed counterterm prescriptions. The stress is exactly
$r\Theta^1$ of (14), the image of the centered symmetric
tensor of [Higher action §5](overlap_higher_action_dec26.md)
**291da9587c301e16e86a6a5c23bbd411f8a86413**.
An antisymmetric difference that is a separated null
creates zero norm on that half-space, also when paired
with an arbitrary completed word on the other side.

## 2. Changing the separating direction

[Generation Corollary 2](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**
identifies the old space on separated words. Each heat
operator is self-adjoint and preserves this subspace.
Both tangential shifts preserve it as well. Hence the
projection commutes with them and the gap between the
supports can be divided at any intermediate plane.

In [Projection Lemma 1](overlap_higher_projection_dec26.md)
**b10f9f6848ef295404d57761261cc4d8e24e401d**
the old quadrant vectors are a graph core for the
positive boost $B$. They have angular margins beyond
both endpoints, so the analytic graph argument uses
only the old representation. For old $Y$ both
projections on its side are redundant. With the
vectors of Outer §2,
$$
   \langle x_b,B y_a\rangle=\langle x_a,y_a\rangle
           \quad\Longrightarrow\quad Bx_b=x_a .
$$
For old $X$ the quarter-turn composed with the
$b$ reflection takes the negative quadrant onto
the positive quadrant, including the invertible
spin action. Testing with these $x_b$ gives
$$
   \langle B x_b,y_a\rangle=\langle x_b,y_b\rangle
           \quad\Longrightarrow\quad By_a=y_b .
$$
This proves equality of the two projected pairings.
With both words general neither pairing has been
identified with the unprojected one.

Consequently the tube functions glue. Their spectral
Laplacian uses $E^2-|\mathbf p|^2\ge0$ only in the old
space. On the two odd rays the half difference of the
values in Projection (6) is half the **sum** of the
two squared norms. For even words the signs of each
reflection character give its two-ray mean. The
odd comparison function $r^{-3}\log r$ has image
$-4r^{-5}$ under the operator
$\partial_r^2+3r^{-1}\partial_r-3r^{-2}$.
In the even all-positive character the order-two
angular terms cancel in the axis sum. Subtracting
the invariant part in that case gives precisely (3).
These uses of Projection Proposition 2 depend on the
support radius and the reflected norms, with no
derivative of an individual factor of a completed word.

## 3. The two flux estimates

A mollified current or stress on the opposite side
is already in the old space. Its point limit exists
there at fixed positive margin. Pairing against the
other class is continuous by positivity, so this
gives the mixed distribution on each fixed-plane
patch. Moving an odd current to the right of an
odd word contributes a minus sign. The absolute
current integral at radius $R$ costs
$$
 C_W R^{4-1-5/2-3/2}\sqrt{\log R}
             = C_W R^{-1}\sqrt{\log R}
$$
by Current limits Lemma 2 and (3).

[Rotations Lemma 3 and (22)–(24)](overlap_rotations_dec26.md)
**85f13a2f3805d247d5966581607b14f31523f1a6**
remove the invariant vectors for the stress and its
massless potential. The even projected factor costs
$R^{-1}$. Thus the positive-mass part is bounded by
$\epsilon_W(R)R^{-4}$ and the potential derivatives
by $C_{W,j}R^{-2-j}$. In two cones the **same**
unprojected stress pairing is obtained since one
side is old. The Hessians therefore differ by at
most $2\epsilon_W(R)R^{-4}$ in the shell. Ray
integration gives the powers $R^{-3},R^{-2}$
for the gradient and potential differences with
the supremum of the tail error. The angular
divergence then costs at most
$$
 C R^4 R^{-1}(R^{-3}+R^{-1}R^{-2})
                  \sup_{r\ge R}\epsilon_W(r) .
$$
It tends to zero. The translation integral costs
$C_W/R$. Conservation away from the full support
makes each enclosure independent of $R$.

## 4. One active position

Use [Symmetry (1)–(2) and Lemma 1](overlap_schedule_symmetry_dec26.md)
**3d37f7dc1b91786a7556e9a66f32785911267f97**
for separated tests. The divergence is a centered
null on a profile derivative. For one active profile
$g$ and enclosing profile $f$, the contact jets
are $f\partial^\beta g=\partial^\beta g$.
The derivative convention gives the shell on the
left of Contacts (1). For the moment, replace the
stress by its symmetric average in the separated
shell. Then the extra terms from differentiating
$x_\rho f$ and $x_\sigma f$ cancel by literal
linearity in the completed product. The jets on
the right now have one coordinate multiplier.

The product rule contributes
$-\beta_\rho\partial^{\beta-e_\rho}g$ when moving
$x_\rho$ inside $\partial^\beta$. Translate the
purely polynomial separated tests and spectators
together. The affine coefficient of $v_\rho$
is the constant-coefficient expression on $g$.
Its vanishing on all these tests applies also to
$x_\rho g$ and eliminates the coordinate term.
After centering, the empty exterior tests the
remaining scalar. Each single-field difference
is now a separated null, so
[Equations Theorem 1](overlap_schedule_field_equations_dec26.md)
**674823e519b703f01a1f50f78ac91f3258a65b38**
extends the identity to the stipulated exterior
products and fixed observations. No fixed auxiliary
observation is translated in this argument.

## 5. Evidence and limits

I used **git hash-object**, **git rev-parse**, **sed**,
**rg**, **python3 -I -B -W error** and
**python3.13 -I -B -W error**. The checks for
[Cone](check_overlap_forward_cone_dec26.py),
[Current limits](check_overlap_charge_limits_dec26.py),
[Sectors](check_overlap_clustered_sectors_dec25.py),
[Rotations](check_overlap_rotations_dec26.py),
[Symmetry](check_overlap_schedule_symmetry_dec26.py) and
[Older](check_overlap_schedule_older_fields_dec26.py)
passed. Independent tests gave 5,460 same-normal,
5,460 opposite-normal and 8,190 perpendicular
reflection identities through five ordered spinors.
On 120 finite projection pairs the compressed values
agreed and the discarded complement was nonzero.
There were 2,268 radial angular divergence checks
and 17,640 coordinate and translated jet checks.
Omitting the potential terms changed 1,845 values,
and omitting the derivative correction changed 3,024.

These tests cover finite identities. The decision
assumes the cited analytic results in the selected
limits. It does not give the spectral cone on the
new orthogonal complement, an individual shell
through another coincident active insertion, a flux
at infinity with fixed observations or a spectral gap.
No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
