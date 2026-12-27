# Scientific scope of the common schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root wrote the package. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.
I also reviewed individual estimates in this package. This review
compares the combined proof to the complete milestone statements.

Proof commit **690e8d8e13649a4c33da63ef1cf564dcaf9dfb7d**.
Map 1.26.0 on main **c26ffd1ab7b04d2df1a0c359c62a289902d50b93**,
[ledger](../../milestones/ledger.json) **9a6564a260211d363b914a1170a5fb5cdea59d2a**,
[assessment](../../milestones/assessment.json) **6cf6871d8b99b036199e6c60b85b157b814f0614**.
The milestone tree is identical at both revisions. I used
[workflow §§1–3](../../milestones/workflow.md) and
[the spin declaration §§2–5](../../milestones/overlap_spin_1_12.md).
The [previous scope §§2–8](overlap_composite_scope_dec25.md)
**9842289a3931dfeb4e4ad8aedaa5e4eaae945f34** predates that declaration.

| Leaf | Decision at the proof commit |
|---|---|
| D03.2.2 | **ACCEPT complete** for the generating physical local-field family |
| D04.2 | **HOLD** the joint coefficients and adjoints on the full list |
| D07.2 | **HOLD** the reflected cross terms with the other physical sources |
| D10.2 | **HOLD** the four-space estimates and limits on that joint list |

## 1. Inputs and identification

I use the analytic hypotheses and proofs cited in the twelve
schedule notes, including the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
at PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I checked that each of the twelve signed estimate reviews accepts
the proof blob present here. All 180 local Markdown pins in the
proofs matched the 82 referenced blobs. I used Git tree, revision,
diff and hash checks and isolated Python via standard input.

The law is the full literal donor overlap with one adjoint
Majorana field, fixed orientation, positive Berezin exponent,
smooth positive-type collar times Wilson factor, even extents,
periodic gauge links and spin antiperiodic in all four directions.
The center background on this trajectory is trivial. The mass is
zero at every depth. The physical polynomial keeps every rank
before division by the integrated vacuum, including both
chiralities and coefficients surviving at zero empty term.
The external center response has separate gates.

[Spin history](overlap_schedule_bands_dec26.md),
[stationarity](overlap_schedule_stationary_dec26.md) and
[integration §§1–4](overlap_schedule_step_dec26.md) supply the
changing orders and nested inversions.
[Responses](overlap_schedule_tangent_dec26.md) and
[ratio (1)–(13)](overlap_schedule_ratio_dec26.md) enter the
two-scheme continuation of [Common (1)–(3)](overlap_schedule_common_dec26.md).
Divisible step exponents give one recurring subsequence across
periods. Both bare spacings and both bare couplings agree there.
The radius estimate is for the new integration. The fixed physical
fit remains that of [the original trajectory §1](overlap_antiperiodic_common_dec25.md),
including the wave reading at $\pm\pi(1,1,1,1)$ and
[local Ward (10)](overlap_antiperiodic_ward_dec25.md).
I use the selected $x_*$ there. The vacuum lower bound in Common
(3) is exponential in the terminal site count, with period-dependent
onset. These facts place the new prescription on the same
microscopic trajectory. They do not identify two fitted insertions.

## 2. D03.2.2 including D03 and D03.2

1. **Uniform distributions.** For $p$ nonidentity labels of
   dimension at most $\Delta$, [Limits (1), (8)–(11)](overlap_schedule_limits_dec26.md)
   and [Translations §§2–3](overlap_schedule_translations_dec26.md)
   give the compact joint supremum seminorm through order
   $r=(D+5+\lceil\Delta\rceil)p+2$ with
   $D=\max(5,4+\lceil p\max(\Delta-4,0)\rceil)$.
   The Fourier power after profile differentiation is
   $p(D+1+\lceil\Delta\rceil)-r=-4p-2$, summable in $4p$
   variables. The Schwartz bound has weight $(1+|y|)^{4p+2}$
   at joint position $y$. Uniformity is in cutoff at fixed period,
   then in period for the cutoff limits. The constants can depend
   on the finite list and test box.
2. **Coincidences and separation.** [Products (2)–(9)](overlap_schedule_products_dec26.md)
   use the reference of the incident subset $I$ alone and zero
   multiple-label readings there. Its subtraction weight is the
   sum of its dimensions minus $4(|I|-1)$. For weight $w'$ and
   $m$ derivatives moved to tests the resulting order is at most
   $(w_I-m)-w'+m=w_I-w'$, also for the scalar.
   The downward projection and upward inverse in (4) recover
   (5) because the $L^4$ children cancel the inverse volume factor.
   Nested terms use the same sublists. Translations (5) averages
   the scalar in the logarithm. The change of a connected
   coefficient of two or more labels vanishes without common
   support. Single expectations can change. Pairwise separated
   words are ordered products of the single fields in the
   corrected scheme. Limits §4 extends this restriction to joint
   tests. [Reflection (12)](overlap_schedule_reflection_dec26.md)
   and Limits (1) identify retained and microscopic starts on
   the tested lists.
3. **Scope exclusion.** No supersymmetry-current contact,
   transformation law or current algebra is inferred.
4. **Physical normalization and full family.** [Fields Lemmas 1–2](overlap_fields_all_dimensions_dec25.md)
   and [Columns §§1–4](overlap_schedule_columns_dec26.md)
   use independent radial connection and spinor jets. They retain
   ordered curvature commutators, arbitrary curvature products and
   every allowed fermion degree before field equations. Products
   (1) converts weight $w$ with $n$ radial curvatures and $k$
   spinors by $a_r^{-w}t_r^n h_r^k$ at its own fixed reference
   level $r$. The clover current keeps the divisor $2/\sqrt{x_*}$
   in the reference units. Every reference length is a fixed
   multiple of the original scale. No containing list changes
   this reading. The increasing orders remove the previous
   dimension ceiling. As a consistency check, all 54,263 sorted
   lists of one to six half-integral or integral weights from
   three through ten obeyed the stated $D$ bound. The required
   reference order never increased in 305,220 single deletions.
5. **Derivatives and common identification.** [Derivatives (2), (8)](overlap_schedule_derivatives_dec26.md)
   use the free derivative decomposition on nonconstant singlets.
   A spinor factor is free and two curvature factors shift positive
   Koszul homology by four. The finite weight filtration lifts this
   result. Total derivatives act on their own profiles before
   restriction to diagonals. In weight four the 24 descendants,
   40 remaining derivative pairs and 21 curvature products exhaust
   the 85 directions without duplicate external fits.

[Local products §§1–3](../../milestones/local_products_1_9.md)
and [ordered differences §§1–3](../../milestones/ordered_ward_1_10.md)
allow a direct proof with a compatible replacement. The earlier
positive-mass first leaves and this massless trajectory have no
common bare mass on which to identify two fits. The new prescription
itself covers the undifferentiated singlets through degree twelve
and arbitrary ordered covariant derivatives together, on one
domain and in the same products. The additional first-leaf
spectator and nonzero test requirements are specific to those
leaves. D03.2.2 asks for the generating physical local fields.
Its completion gives no identification of an independent fit or
of the entire measured source hierarchy.

## 3. The missing joint estimate

[The residual requirements §1](../../milestones/spectral_sources_1_11.md)
retain the other generators, joint extension and reflected cross
terms. [Family §1](overlap_mixed_family_dec25.md) and
[Tags §§1, 4–6](overlap_antiperiodic_tags_dec25.md) include ordinary
and corrected equation rows, shared noise, measured graph arguments,
gauge averages and [the sixteen columns](overlap_spectrum_moments_dec25.md)
including the spatial frame and six planes. The renormalized local
marks in that list stop at currents and pairs. [Earlier products §§4–7](overlap_composite_products_dec25.md)
extend that argument through dimension four on their prescription.

For example include a local four-gluino singlet of weight six
with an ordinary and a corrected equation probe contracted to a
singlet on a common measured graph. Their profiles may meet.
[Raw (1)](overlap_mixed_raw_dec25.md) has the incident term
$\xi^T F C^{-1}B_t^T\zeta$ on the whole output ket, with $\xi$
the equation source, $F$ its row before the overlap, $C$ the
charge matrix and $\zeta$ the source for the retained rows $B_t$.
The previous estimate of its action uses those actual rows.
[Sewing (1)–(3)](overlap_mixed_sewing_dec25.md) also uses the
associated history, grid incidence and compensated variation.
Family §1 item 3 limits the raw estimate to its prescribed
retained birth. Products (12) supplies an operator norm for
the new retained insertion. It does not itself transfer Raw
and Sewing to the changing columns and histories. Limits (1)
tests the centered output at fixed level. Translations (6)
leaves these auxiliary observations fixed. Neither bound tests
the missing microscopic probes. A further diagonal selection
of the two marginal limits cannot determine this coefficient.

## 4. D04.2 including D04

1. **Common sequence.** Limits §§2–4 select all fixed singlet
   degrees, dimensions, periods and fixed observing levels on a
   single cutoff subsequence, then one subsequence in volume.
   The compact transfer at fixed arguments acts on the already
   subtracted coefficient density. Section 3 above prevents a
   conclusion for the full joint list.
2. **Identities and extension.** The empty reading is one.
   Products §§2–4 and Derivatives §4 preserve multilinearity,
   graded order and sublists. Limits (10) and Translations
   (8)–(10) give adjoints even across a plane for the physical
   singlets. The D03 estimates apply there. Joint extension and
   compatible adjoints with all the measured rows remain open.
3. **Selection.** Only subsequential existence is used.
4. **Full scope.** Hold for the mixed coefficients in §3.
   This objection requires no extra composite Ward equation.

## 5. D07.2 including D07

1. **Passage of positivity.** Reflection (1), (10)–(12) first
   compare at fixed retained level and period, then remove the
   retained-level error. Limits §§2–4 pass the finite matrices
   through cutoff and volume. Translations (9) is a congruence
   by the even scalar correction on each half. Equation (10)
   gives every real offset of the coordinate time plane on
   singlets, with joint tests strictly in the half space.
2. **Signs and contacts.** For $b_I$ odd labels Reflection (14)
   gives $\mathrm i^{b_I}(-1)^{b_I(b_I-1)/2}=\mathrm i^{b_I\bmod 2}$. No contact joins opposite strict
   halves. Internal contacts and undivided saturated contributions
   are kept, as in [Saturation §1](overlap_mixed_saturation_dec25.md).
3. **Full scope.** The fixed auxiliary reads retain their grid
   and margins. Tags Theorem 3 supplies its own reflected form.
   Cross terms involving the higher singlets and the measured
   physical words in §3 remain unproved on one D10 hierarchy.
   This holds the full claim independently of any oblique-plane
   symmetry, reconstruction, clustering or gap question.

## 6. D10.2 including D10

1. **Scale and sequence.** Section 1 and Limits (9) give the
   fixed-scale four-space hierarchy on the new list. The mixed
   list in §3 still lacks its common limit.
2. **Boundaries, sectors and order.** Cutoff first at each
   selected equal side $d=3^i$, then increasing selected sides.
   No mass limit or interchange is used. The stated spin,
   orientation and all admitted index contributions are kept in
   the common integral. There is no separate normalization by
   sector. Joint saturation with the other sources is subject
   to the same missing comparison.
3. **Volume estimates.** Limits §§3–5 bound filled cells and
   use four reflection steps with power $M^{-4}$ for $M$
   cells per side. This removes the extensive cost before the
   dense extension. The second selection includes fixed local
   integrable auxiliary tests. The resulting uniform bounds
   concern cutoff limits and do not supply the missing joint
   estimates of §3.
4. **Full scope.** Hold until the same limit and uniform
   distributional extension include all prescribed source
   families together.

Signed OpenAI Codex GPT-6 /root/heat_audit under Li Botao,
26 December 2026 UTC. Distinct same-family internal AI scientific
scope review. No ledger change, human refereeing or formal verification.
