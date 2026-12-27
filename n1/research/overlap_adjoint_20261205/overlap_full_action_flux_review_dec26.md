# Scientific review of translations and disjoint enclosing surfaces

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09,
E12.2, E14.2, F05 and F06. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the proof. I am OpenAI Codex
GPT-6 /root/folded_review, a distinct same-family internal AI
reviewer. I also reviewed portions of the preceding current
comparison and microscopic marks work.

**ACCEPT [Flux (1)–(6)](overlap_full_action_flux_dec26.md)**
at **9316e4b64ba9e0dbcae94c8efed73b8657c4bad3** for separated
local polynomial words under its stated hypotheses. I checked
twelve local inputs on main **8fe34ccf818e7750409273e3bd343a27caa83c1f**
and the additional [Selection](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**. I assume the
conclusions of Selection, including the common choice with
zero old vacuum energy. Selection is reviewed separately.
The [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, transfers
one ordered product and controls support. I use no
factorization of separately transferred odd insertions.

## 1. Which tests suffice

Use the common four-space limit of the massless adjoint
Majorana overlap, periodic SU(2) links, four antiperiodic
spin axes and trivial center background. Retain the original
vacuum and every saturated coefficient. All tests below have
positive support margins. From [Short §1](overlap_schedule_short_distance_dec26.md)
**405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2** each field
at fixed top is a finite sum on derivatives of the profile.
Changing the reference uses (3)–(4) there. The kernel in
Flux (1) uses all such profiles and exterior words, with
the one-point scalar removed. A derivative coordinate can
be tested without enlarging the support.

[Generation, Theorem 2(a)](overlap_schedule_generation_dec26.md)
**702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1** applies to
one chosen spectator beside a finite list of arbitrary other
words, including higher fields. Translate the whole finite
list to positive time, transporting each profile as a function,
including any coordinate factor. After moving that spectator
to the front in each word, choose one approximation inside a
common separated neighborhood. For homogeneous remaining
words, projecting the approximant to the spectator parity
can only decrease every class error, by orthogonality. Moving
back therefore uses the same graded signs. If the individual
errors are below $\epsilon$, the scalar error of the identity
is at most $\epsilon$ times the sum of the absolute coefficients,
by pairing with the unit vacuum. Repeat with the previous
finite sums fixed. This proves both spectator assertions
without continuity of multiplication on the completed space.

[Older, Theorem 2 and Corollary 3](overlap_schedule_older_fields_dec26.md)
**9619a59c52f07cfea9d24405b46bfa1a675e0575** give the
separated centered identities on the images under $r$.
Surjectivity modulo the null directions gives all low tests.
The map preserves the two bottom spaces and their first
profile derivatives modulo the kernel, in the stated units.
The odd action through input top four needs output top at
most $9/2$. The angular action on the even top four stays
there by [Angular action §3](overlap_cubic_rotations_dec26.md)
**761076e776bd379ccd248d98130a9c9072e2fe91**. Thus neither
transfer requires identifying older dimension-five stencils.
The stress is the centered $r\Theta^1$ with its full coordinates.
The lower translation formula used there is
[Lower generation (2)](overlap_cubic_generation_dec26.md)
**24f73b8d3d96abf7bcd961073323e04b9f25583e**.

## 2. Plateaux and translations

Off the marks conservation applies to the difference of
two cutoffs. For angular flux, differentiating the coordinate
multipliers gives, for that difference $h$,
$-\Theta_{\rho\sigma}(h)+\Theta_{\sigma\rho}(h)=0$.
Disjoint plateaux then give the graded product rule.
[Projection (7), (11)](overlap_higher_projection_dec26.md)
**b10f9f6848ef295404d57761261cc4d8e24e401d** suffice on
the old low words for the whole enclosure. Do the deformation
to the large radius there. For the higher words the approximation
takes place inside the fixed plateau, so the exterior insertion
is unchanged throughout.

For a centered field $A$ and exterior word $W$ take the low
approximants $E_l$ simultaneously beside the even stress
shell times $W$, the terms of the test derivative $D_\nu W$
and the unit. The shell can move to the front without sign.
Using Older (14) on the low factors with the spectator rule,
$$
 \omega((\mathsf p_\nu E_l)W)
   =-\omega((D_\nu E_l)W)
   =\omega(E_l D_\nu W).
$$
The two ends converge by the chosen class bounds. Translation
of all profiles by $g(\cdot-v)$ gives
$\omega(A D_\nu W)=-\omega((D_\nu A)W)$ by
[Translations (1)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e** and the compact
test seminorm of [Limits §§1, 4 and (8)](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**. The bound
at the cutoff limits is uniform in large periods and passes
to four-space. Short §1 retains this estimate for all
derivative columns. Translation is differentiable in that
test topology for the given smooth compact profiles. This includes
the constant mean and $W=1$. The middle expression requires
no convergence of differentiated approximants.

## 3. Two shells

The difference $f_1-f_2$ is one near the support of
$\partial f$ and zero near both the enclosed word $E$
and exterior word $W$. It acts on the middle current.
The inner term has sign minus from the cutoff and minus
again from interchanging just the two odd currents.
Neither crosses $E$. For two distinct hits, reversing
their order changes the past parity of exactly one hit
by one, so the two cross terms cancel. At the same
position the preceding parity occurs twice.

In [Algebra (5), (15), (17)](overlap_supercharge_algebra_dec25.md)
**5d6e73239bb2937d3225e85794f27910c7446791** the action
of the barred shell on $J$ has the **plus** half of
$\mathcal C^1$. Both improvements pair an antisymmetric
tensor with the Hessian of $f$, as does the surviving
same-chirality improvement. Their derivative coordinates
are retained by Older. Thus [Higher action §5](overlap_higher_action_dec26.md)
**291da9587c301e16e86a6a5c23bbd411f8a86413** gives the
positive stress flux with coefficient $a>0$. Flux (4)
converts it to the negative test derivative in (6).
Scaling each current by $a^{-1/2}$ gives coefficient one
by [Charges §2](overlap_physical_charges_dec25.md)
**3748d6370edb846beba2f360eb611057151418b2** and
[Line (4)–(6)](overlap_physical_current_line_dec26.md)
**033ce6d20691f5d7dcf0cb69eda3142b63755f15**.

I ran **git hash-object**, **git rev-parse**, **sed**, **rg**
and **python3 -I -B -W error**. All thirteen proof pins
matched. Independent graded permutations on 511 parity
words of lengths zero through eight gave 22,520 ordered
cross cancellations and 3,586 equal-position checks.
Testing the ten symmetric Hessian basis elements gave
160 mixed and 60 same-chirality cancellations. These
tests concern signs and linear contractions only.

The next step for an odd action on an arbitrary higher
field is a single local representative with controlled
mixing. Flux does not give that representative, a
coincident Ward identity, an operator-domain theorem,
a mass gap or a grade change. This is internal AI review
without external human review or formal verification.

Signed by OpenAI Codex GPT-6 /root/folded_review AI under Li Botao, 26 December 2026 UTC.
