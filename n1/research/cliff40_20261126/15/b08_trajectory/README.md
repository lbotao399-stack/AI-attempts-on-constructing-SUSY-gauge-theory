# Actual connected mass responses toward B08

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
ChatGPT, GPT-6 Astra Pro; coordinating author and three separately
tasked internal AI authors/reviewers.

**New result:** the complete actual first compact block now has a
spatial bound for the connected three-observable mass-score term
identified as missing in PR164. The bound includes all original
source contacts and the compact complement. A further theorem
controls every fixed exterior degree and its normalized mass
response. **B08 remains open; the Wilson score remains 40.**

## Proofs

| File | Established result |
|---|---|
| [Complete source mass derivatives](complete_source_mass_jets.md) | All mass derivatives in the original compact atom norm, the full scalar score, all three source kernels, unchanged spatial decay for mixed link/mass derivatives, and an exact analytic mass-displacement bound |
| [Actual marked quartic](actual_marked_quartic.md) | Full-source fourth-degree mass response with the complete connected score; a separate explicit quadratic-coupling bound for every retained four-gluino coefficient |
| [Every fixed degree](every_order_connected_mass_response.md) | Explicit volume-independent connected and mass-response bounds at every fixed degree, with all partition, source and support multiplicities paid |

The exact quadratic expression is the existing `q_2`, with retained
field `chi`, original sources `eta`, canonical original source map
`F`, and the entire lifted inverse `G`. The normalized derivative is

\[
\begin{aligned}
\partial_m[-\log\mathbb E_m e^{q_2}]_4
={}&-\operatorname{Cov}_m(\partial_mq_2,q_2)\\
&-\frac12\mathbb E_m\left[
(q_2-\mathbb E_mq_2)^2
\left(\frac12\operatorname{Tr}G
-\mathbb E_m\frac12\operatorname{Tr}G\right)\right].
\end{aligned}
\]

The exact algebra already existed. The new proof bounds its full
three-observable term in the actual law, using all three covariance
cuts. One cut alone would leave one score position unsummed. The
optimized bound has two connecting edges, with rate `kappa/2` in
the complete original-source norm. The smooth retained-field
calculation has rate `kappa/4` and an explicit factor `g^2`.
The constants `80/3`, `4000`, `150` and `4500`, and every remaining
factor, are expanded in the marked-quartic proof.

The compact atom calculation supplies, with the original full
row/column and rooted norms,

\[
\begin{aligned}
\operatorname{root}(\partial_m^nG)
&\le n!(n+1)\operatorname{root}(G)\operatorname{row}(G)^n,\\
\operatorname{root}(\partial_m^n\log\mathcal W_f)
&\le6n!\operatorname{root}(G)\operatorname{row}(G)^{n-1},
\qquad n\ge1.
\end{aligned}
\]

These local trace prices avoid an artificial volume factor. They
do not bound the entire unrooted trace by a volume-independent
number. Every physical source row, source contact, spinor and
adjoint-color coordinate remains.

## One actual law and the scope of its constants

The input is PR53 at
`dd8b8f0bfa02826bef7d94f874f9f5609e1be24b`: the canonical normalized
81-path gauge kernel with the **forest Majorana average**, its
original thermal sign, complete compact domain, arbitrary flat
holonomies in the admitted intrinsic-curvature rectangle, and
`|m| <= 1/2592`. Its exact positive scalar law contains the lifted
Pfaffian and every gauge-kernel normalizer. It includes all rough
complementary fields in the actual replica argument.

The forest average is constant in the integrated forest variables.
The preceding PR166 packet uses a different raw centered shortest-path
average. This packet does not identify those averages or transfer
conditional-law constants between them. The older `joint_defect/`
and `joint_domain/` packets are preserved exactly.

The body-normalized expectation above is also distinct from the
physical functional after the retained Majorana integral. That
integral retains its entire signed Pfaffian. No physical partition
lower bound is obtained by discarding it.

## What remains before B08 can be accepted

The every-degree calculation gives spatial rates `kappa/(n-1)`
for degree `2n`, and `kappa/n` for its mass response. Thus its
proved intervals have empty common positive intersection:

\[
\bigcap_{n\ge2}(0,\kappa/n)=\varnothing.
\]

This is a limitation of these estimates, not an obstruction to a
stronger theorem for the actual law. The bounds have not been
summed at one fixed positive source radius either.

The proposed blocking proof still needs a fixed-domain connected
supplier for the complete generated interaction and its marks,
admission of each actual later law, the physical signed
normalization, the original Ward endpoint and slope estimates at
fixed output coupling, and the combined generated mass with its
opposite compensator. Higher retained degrees can contribute
after integration even to a fixed original-source coefficient.

B08 does not formally require every C15 clause. A direct proof
with the original mass condition and the required physical
locality/source domain could bypass this particular norm. No
such complete trajectory proof is claimed here. The frozen
criterion, route records and assessment are unchanged; see the
[separate criterion audit](reviews/criterion_audit.md).

## Reproduce the finite checks

From this directory, with the declared Python dependency:

```sh
python3 -I -B verify_complete_source_mass_jets.py
python3 -I -B verify_actual_marked_quartic.py
python3 -I -B verify_every_order_connected_mass_response.py --check
```

The finite fixtures retain all their declared coordinates. They
are explicitly auxiliary algebra fixtures, not finite Wilson
trajectory certificates. Removing original-source contacts or
the normalized mass score is detected. Spatial and volume
uniformity are established by the written proofs at the stated
scope. No Lean verification is claimed.

[Verification record](verification.json) ·
[Immutable source registry](source_registry.json) ·
[Work packet and attribution](work_packet.md) ·
[Continuation](CONTINUE.md)

## Separate internal reviews

- [Marked-quartic review](reviews/marked_quartic_independent_review.md):
  `/root/b08_source_domain`, with independent frozen replay.
- [Every-degree review](reviews/every_order_review.md):
  `/root/b08_mass_flow`, with independent frozen replay.
- [Source mass-derivative review](reviews/source_mass_jets_review.md):
  `/root/b08_scope_review`, with independent frozen replay.
- [Integration and gate review](reviews/integration_review.md):
  `/root/b08_scope_review`.

These are separately tasked internal reviews by the same AI model
family, not external human refereeing or formal proof checking.
