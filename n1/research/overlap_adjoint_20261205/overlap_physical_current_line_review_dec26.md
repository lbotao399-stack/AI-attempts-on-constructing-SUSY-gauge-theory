# Scientific review of the physical current and its finite determination

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2
and E12.2 inputs. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. I previously reviewed the comparison
scope and the separated deletion estimate.

**ACCEPT [the physical current §§1–5](overlap_physical_current_line_dec26.md)**
at blob **033ce6d20691f5d7dcf0cb69eda3142b63755f15** under its
cited analytic hypotheses. All 15 local pins match
**4f0e0ac470d522dbe1e8a4e1e14a7191c1a8674a**. The 14 other than
[Conservation](overlap_physical_current_breaking_dec26.md)
**477bdb1d3696b666bd5bb1da8248c4c04b4c15c4** match input main
**a8f4b4412fdca3f43097c42baced9ec4b06f1275**. I use its
[signed review](overlap_physical_current_breaking_review_dec26.md)
**fb2addebde933c5c3ba594ccc30870086316113c** with the stated
use of [PR 947](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/679242063053782c7e02122ea8deba68e1107ee6/n1/research/overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
**0992360b2935d173f30409d694a615f25f76e188** and the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

## 1. Units and identification of the line

[Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
**9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1** compares readings
per physical volume on the same microscopic history. At weight
$7/2$, [Original inverse (6)](overlap_division_inverse_dec24.md)
gives the reference conversion in (3). In contrast a root reading
$v$ has per-volume argument $(a_0^1)^{-4}v$ by
[Distances (2)](overlap_short_distance_dec25.md) at $q=0$.
Using both conversions on that same input would be incorrect.

In scheme 2 the ordered inverse on weighted stencils in
Conservation (2) gives exactly
$$
 a_N^4(h_Nt_N)C^2\,(a_0^2)^{-4}
       (L_1^4 M_0^2)\cdots(L_N^4 M_{N-1}^2)=1 .
$$
Here $C^2$ is the map to unweighted stencils and the superscript
on $M_s^2$ denotes the scheme. Adjacent matrix factors cancel
in reverse order, leaving $(a_N/a_0^2)^4$ times the fourth
power of the full mesh ratio. With $U_{d,N}=(C^2)^{-1}C^1$,
this proves (6) including the physical cell volume and the
positive normalization factor. The bare admixture of $T$ is
retained through the transport.

Proper signed rotations and charge restrict the intertwiner to
the two covariant combinations $S,T$ by [Original current Lemma 2](overlap_supercurrent_separated_dec25.md).
Reflection takes the conjugate coordinates to the other chirality.
The nonzero unit combination in Conservation (10) has a positive
separated reflected test by Matching §3. Its preimage kills all
original separated divergence tests, since the second current
can be varied over the whole space. [Phase §4](overlap_current_phase_dec25.md)
then gives the unique original line. This argument identifies the
line using two-point functions. Conservation (10) supplies its
vanishing divergence with arbitrary prescribed spectators.

## 2. The four-dimensional space

For arbitrary constant coefficients on the four vector directions,
[All currents Theorem 1(b)](overlap_conserved_currents_dec26.md)
**615d342cca4de3ea3dff06cbdcb0570065708cfa** bounds the kernel
of the separated tests by the four original spin components.
The two conserved chiral pairs give the reverse inclusion.
Carrying the second arguments by $U$ composes the resulting rows
with the invertible change on the first argument. Thus their
limiting rank is $4\cdot24-4=92$.

My objection at **cc0876babc072a81282d46e8e102690c326fa81d**
is resolved. Exactly 92 scalar rows on 96 coordinates force four
zero eigenvalues even at finite cutoff. The corrected paragraph
distinguishes that kernel from conservation on all tests.
Additional rows can lift those zeros. Entrywise convergence in the
prescribed order gives convergence in operator norm. The fifth
eigenvalue is therefore eventually at least half its limiting
positive value. Restricting the sum of squares to the orthogonal
complement of the lowest four yields (2). The isolated spectral
subspace converges first at fixed period and then in volume. The
lower bound on the Hermitian part in Matching (6) separately
prevents unbounded reference vectors with bounded basis pairings.
No finite-cutoff positivity of the overlap functional is needed.

## 3. Normalization, projection and products

[Charges (6) and Theorem 1](overlap_physical_charges_dec25.md)
**3748d6370edb846beba2f360eb611057151418b2** gives a common
$a>0$ for the two scalar probes. [Action Lemma 3](overlap_supercharge_action_dec25.md)
uses one additional separated bilinear to detect a nonzero
derivative. Together with the basis of the four $t^\nu$ this
gives a nonzero denominator for some choices. In (4) the inner
shell has the opposite sign, and interchanging its two odd
currents supplies the second minus. The gradients have mutually
separated supports in each summand, also separated from $B$ and
the exterior word. Matching (7) applies with the same derivatives.
Reflected rescaling multiplies the coefficient by the squared
modulus, so (5) gives exactly one up to the initial phase.

The Hermitian projection in (7) acts on the two mixing coordinates.
Its denominator stays nonzero by the unit choice. At each selected
period it converges to the projection for $u_d$. Only the second
limit forces the target difference to vanish. Invertibility of $U$
and the nonzero target give the lower bound on the projected
coefficient on the resulting tail. This suffices for (9) of
Conservation on its physical and centered auxiliary marginal.
There is no rate claimed on the mixed retained start.

For [Contacts §4](overlap_current_comparison_contacts_dec26.md)
**4672fd94a4703353106bbe6690ebfc8e80f1a6c3**, take the inverse
images of the projected arguments throughout the finite partition
formula. The change of singleton is applied once. Every incident
block inherits the same current factors. The field output on an
odd pair and the signed scalar terms, including scalars incident
on such outputs, remain in the formula. The difference from the
target is bounded termwise by the subtracted distribution estimates,
the bounded inverse maps and (7). A separated current cannot join
a changed spectator block. Profile derivatives preserve the
required supports. In [Joint (1)](overlap_joint_schedule_limits_dec26.md)
use one $t(N)$ on every sublist with all incident corrections.
Pass first at each period and then by [Volume §§3–4](overlap_joint_schedule_volume_dec26.md)
on the selected periods, retaining the common vacuum and all
admitted saturations. This proves (8) on the stated domain.

At this weight an invariant polynomial curl would need an odd
field of weight $5/2$. A differentiated single adjoint has no
singlet and three slots already have weight $9/2$. In any case
the symmetric second test derivative kills a curl. Distributions
supported on incident diagonals vanish on the separated shell
tests, whatever their finite local normal order.

## 4. Checks and boundary

I used Git tree, revision and blob reads and Python 3.13 with
**-I -B -W error**. Replacing the revised rank paragraph by the
previous one reproduced the old blob. In separate exact checks
via standard input I expanded the two momentum terms of the
free divergence as polynomials in four independent spinors.
The four coefficient matrices each had 34 monomial rows and
24 columns. Their ranks were $24,22,22,24$. I checked the rank
and transported kernel on three perturbed 92-row systems and
verified that four added rows restored rank 96 in those examples.
I also tested 25 complex projectors, 75 scaling and reflection
cases, eight histories with noncommuting lifts and 24 negative
controls for inversion or duplicate application. The repository
checks for [All currents](check_overlap_conserved_currents_dec26.py),
[Matching](check_overlap_current_comparison_dec26.py),
[Phase](check_overlap_current_phase_dec25.py),
[Charges](check_overlap_physical_charges_dec25.py),
[Action](check_overlap_supercharge_action_dec25.py) and
[Original current](check_overlap_supercurrent_separated_dec25.py)
passed. Finite checks do not establish the analytic limits.

Acceptance includes the physical normalization tested with low
spectators and separated conservation on the whole prescribed
hierarchy. A nested transformation with arbitrary higher spectators,
a raw microscopic mixed limit, determination of all higher contacts,
formal verification and a gap are outside this review. No grade
decision is made.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
