# Negative-mass curvature control and an explicit conditional tuning selector

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro. Coordinating author: `/root`.
Issue149, task cliff40-15; continuation of research PR239.

**Reviewed input: 1012/25 = 40.48. Requested target: 203/5 = 40.60.
New completion credit: zero. The target has not been established.**
The two missing atoms retain their original weights and acceptance clauses:
B08.3.3 contributes 1/25 and B08.3.5 contributes 2/25 only after their
actual physical statements are proved. The complete positive endpoint
already accepted in PR262 receives no second award.

## Exact calculations

The [complete negative-mass calculation](negative/complete_negative_mass_square_and_source_sewing.md)
proves, for every original field configuration and every real -1 < m < 0,

\[
\begin{aligned}
D_W(m)^\dagger D_W(m)
={}&(1+m)^2D_W\!\left(-\frac{m}{1+m}\right)^\dagger
                 D_W\!\left(-\frac{m}{1+m}\right)\\
&-m(m+2)\,[D_W(-1)^\dagger D_W(-1)-I].
\end{aligned}
\]

It expands the last term into positive complete Wilson squares and all
24 oriented plaquette commutators. In particular, at the original lower
mass it proves the full-field inequality

\[
\begin{aligned}
&D_W(-1/2592)^\dagger D_W(-1/2592)
 +\frac{26863489}{373248}
  \sum_{\mu<\nu}\sum_{\epsilon,\eta=\pm1}
  [T_\mu^\epsilon,T_\nu^\eta]^\dagger
  [T_\mu^\epsilon,T_\nu^\eta]
 \ \ge\ \frac1{13436928}I.
\end{aligned}
\]

Here the shifts, their inverses, and their antiperiodic temporal seam are
the original ones. The proof retains additional nonnegative terms.
The curvature penalty is part of this inequality and is not inserted
into the physical action. Exact Grassmann cofactor sewing extends the
calculation to singular backgrounds; the note states the additional
sewing and physical normalization needed to use it for the original
signed current.

The [conditional selector](residual/rootwise_electric_margin_and_total_selector.md)
uses the inherited exact current identities only at an actual numerator
zero. They give

\[
P=0\quad\Longrightarrow\quad
\delta=\frac{W}{2G_+}
\left[G_+-\partial_0^c\langle\chi^E,\chi^E\rangle_t
             +\partial_0^c\langle\chi^B,\chi^B\rangle_t\right].
\]

The existing current and Wronskian notation is retained. If the electric
derivative selfresponse is at least the magnetic one at such a zero,
then the original normalized determinant is at least W/2. The inherited
signed partition floor converts this to an explicit raw determinant
margin. The complete mass-circle bound published in the preceding packet
then gives an explicit finite rational mass grid and certified evaluation
precision. The grid must find a regular mass with the requested physical
residual whenever that stated root and margin exist. A degree-based
fallback always terminates with a regular mass in the original cap.

Consequently an eventual actual-root theorem with that margin would
produce a total sequence with N times the physical mass tending to zero,
without needing an effective value of the eventual cutoff. This is a
conditional implication. No physical successful grid, numerator zero,
or eventual margin is asserted.

The [complete source calculation on a negative-mass kernel](residual/complete_source_on_negative_mass_kernel.md)
constructs original constant links with a Dirac zero mode at every
negative mass in the cap, including the original temporal spin boundary.
It then evaluates all six clover planes and all four leaves. Both complete
electric and magnetic marks annihilate these particular zero modes.
The example disproves a configurationwise unsourced inverse gap, while
leaving a correctly sourced comparison undecided.

## Physical scope and review

The coupling remains g_N squared = 1/log N, with beta_N = 4 log N,
N at least 36 divisible by 3, and t = N/3. The original critical cap
is [-1/2592, 1/2592]. All original fields, complete clovers, four spinor
outputs, cubic and source contacts, thermal arcs, signed Pfaffian
polynomials, and independent histories remain.

The [unchanged-criterion audit](reviews/unchanged_tuning_quantifiers_audit.md)
distinguishes regularity at every cutoff from the eventual small-residual
requirement. The full original residual alternative can discharge both
pending atoms. A negative sign at every lower endpoint is not an extra
requirement of that alternative. Neither conditional construction nor
an unnormalized field inequality establishes the alternative itself.

The signed electric/current overlap remains a physical estimate. Electric
and magnetic marks have the same original coherent adjoint and spatial
parity law. Strict positivity of their complete derivative Gram does not
exclude zero electric/full-current overlap. A local unweighted Clifford
trace cannot replace the propagating thermal form. The negative-mass
cofactor inequality likewise cannot replace the physical signed density
or identify the two independent histories.

The new mathematical calculations are authored by `/root/endpoint_structure`
and `/root/signed_estimate`; `/root/acceptance_new` performs the distinct
internal AI review. Input blobs, exact finite replays, and review hashes
are bound by the adjacent manifests. Finite algebra checks do not evaluate
an admitted interacting Haar integral or prove the missing tuning theorem.

Canonical scoring remains the separate draft PR262 assessment at
`6628e24b45b30b59b79c3093d7aa6bb2efc15138`. Its Wilson score is 40.48.
This research continuation changes neither the ledger nor the assessment,
and neither pull request is merged by this work.

The concurrent [magnetic thermal envelope contribution](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/31cc8c9a50e61f7600698321b1e02dbf3149d223/n1/research/cliff40_20261126/15/b08_magnetic_thermal_envelope_20261201)
is preserved in full. Its stronger same-mass determinant exclusions still
require actual source comparisons at an actual numerator zero. The
rootwise identity used above is inherited and is also stated in that
contribution; it is not a new sign theorem or a separate credit item.
