# Varying-midpoint native auxiliary heat Gram, actual Step18 supplier

Native Dots Astra local research contribution under Yunbo Sun (Renko6626);
existing Issue #1655 / owner formalization PR #1639, following the actual
native referee proposal around PRs #2089/#2095/#2098. No new claim,
remote write, Codex run, ledger change or proof of full Step18.

## Provenance / exact narrow port

Input latest main 18d7a830358f7ff2000460fe08fa192d3bf68301.
Original cited native source pin 21aa7de783c808e53c3dddec4750dd5d67189279;
fetched precisely this missing object read-only. Native directory
n1/research/mass_gap_u05_twisted_vacuum_20261230 is byte-identical
between the two commits (empty Git diff). Forty extracted relevant
native source files are individually verified in source/ against
BOTH pins, by provenance.py and ORIGINAL_SHA256SUMS. The three
referee sources in that folder are from latest main:

- native_referee_trajectory_sector_packet105_20261230/PR2089-actual-native-varying-midpoint-crossing-operator-source-for-Paper-Step18-dec30.md:
  exact separated v_x,v_y and reversed removal proposal.
- native_referee_linear_gaussian_packet104_20261230/PR2089-actual-magnetic-Wilson-heat-complex-half-word-Gram-extension-referee-Step18-dec30.md:
  arbitrary complex endcaps, actual gauge-invariant words, grade and source limitations.
- native_referee_trajectory_sector_packet105_20261230/ActualHeatHalfWord432.lean:
  byte-identical 4.32 proof imported as a module and replayed unchanged.

Original native source uses Lean 4.19 and a 2,324-module upstream physical
graph; no corresponding prebuilt graph here and the shared disk has
limited headroom. We did NOT rebuild or claim replay of that original
umbrella. Instead the relevant pure finite operator declarations and
actual Flow proof are a source-derived Lean 4.32 port on the already
built owner project, Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.
Proof bodies are mostly byte-preserved with targeted API changes
(Matrix.L2OpNorm to Matrix.Norms.L2Operator, scalar conj to star,
NormedSpace.exp with explicit scalar argument to scalar-independent
NormedSpace.exp; explicit rational restriction for the new exp theorem;
changed simp / deprecated continuous-operator APIs). The port removes
unrelated import/physical declaration chains, not any used mathematical
hypotheses. It preserves the actual State, finite occupation matrices,
Klein sign, twoSides, quantize, first, secondSide, emit, many, real both,
corrected product, positive_flow, compare_exp, and initial/mass endcap
definitions. PORT_DIFF.patch (reproducible by non-mutating port_diff.py)
exposes all version-level body differences against the exact projected
source declarations. This port is isolated in the same TwistedVacuum
namespace for literal correspondence and must not be co-imported with an
independent copy of those original declarations. Unused source files
provide provenance and context, not asserted compilation of the whole
physical geometry.

## Exact new results

1. Actual polarized cross blocks. MidpointCrossing432.lean defines
   G_xy(i,j) = sum_l s_l v_x(l,i) conj(v_y(l,j)),
   P_xy = [[H_x,-G_xy],[-G_yx,-H_y]].
   Both vectors have the SAME actual channel index set, not independently
   summed midpoint/color channels. Real coefficients imply G_yx=G_xy^*
   and P_xy is Hermitian if both diagonal matrices are.
   Polarization of the literal native emit/act definitions gives

   both(e_+(v_x),e_+(v_y))X
     = sum_ij v_x(i) conj(v_y(j)) a_+(i) X a_-(j)

   both(e_-(v_x),e_-(v_y))X
     = sum_ij v_y(i) conj(v_x(j)) a_-(j) X a_+(i).

   The removal sum is the reversed cross block, NOT G_xy. Actual native
   opposite-side CAR signs (Products first_second/second_first) yield
   precisely the two negative blocks. decomposeXY identifies the full
   quantize(twoSides r) action with both drifts plus both creation/removal
   channel sandwiches; it retains the original trace cancellation
   trace H_y=0.

2. Full exponential, unsigned actual Flow. NativeFlow432.lean ports the
   actual corrected t^2 drift product and original Flow receiver, not a
   substituted generic map or a first-order heat approximation.
   MidpointFlow432.lean defines the exact side-dependent scatterXY:
   sqrt(u) * emit p (v x l), and original localDrift H u x.
   By the exact square-root identity, scatterEqXY proves the generators
   agree on every occupation matrix and scatterHeatXY invokes original
   compare_exp for the entire exponential. In the unsigned AP case
   s_l=1, midpoint_positive_flow uses original positive_flow and arbitrary
   half-specific U,L. It is an unnormalized finite matrix-element result.

3. Full complex Gram and distinct half endcaps. Native Adjoint flip port
   and midpoint_complex_swap prove Hermiticity for any real signed
   channels. midpoint_complex_quadratic lifts actual half arguments to
   finite indices (allows repeated fields with different endcaps),
   modifying each final left endcap by conj(c_i), and uses prior real
   positive_flow on lifted arguments and unit real coefficients. The
   quadratic form is sum_ij conj(c_i) K_ij c_j. midpoint_complex_psd is
   literal Mathlib Matrix.PosSemidef for unsigned channels. NO signed
   magnetic PSD claim.

4. Native pairing and words. The #2098 exact graded upper-word result is
   specialized to literal native first/secondSide actions, Klein
   involution and odd adjoints proved from actual occupation matrices.
   Written order is retained including repeated slots; for distinct slots
   the literal anticommutator vanishes, unlike repeated slots.
   native_upper_pair retains its actual matrix-grade premise. The
   original Separate/Relations/Pure/BothSides/Endcaps port recovers the
   paired onsite exponential and actual initialVector. midpoint_kernel_pair
   maps the unchanged native initial and mass action identities to the
   exact varying-midpoint thermal matrix element, and midpoint_thermal_psd
   gives unsigned finite thermal PSD. midpoint_endword_psd allows literal
   ordered native final endwords and complex scalar weights on each
   indexed half. It does not identify paper overlap contact insertions
   or physical reflected words by operator name alone.

## Remaining literal physical suppliers

This resolves the finite varying-midpoint OPERATOR ALGEBRA and full
auxiliary operator heat Gram consumer at the proposed separated
half-vector interface. To use it for actual paper Step18, the genuine
shared fine midpoint Haar boundary G must supply these same channel
vectors, coarse crossing links/normal spin projectors, two traceless
Hermitian half drifts and the corresponding same-target start_action /
mass_action. Actual separable gauge/collar weights W0(G) W+(x,G) W+(y,G)
and strict-half gauge-invariant words/dressing must be established on the
very same original slab; then shared boundary integration and ordinary
Haar halves integration are performed ONCE with the actual nonnegative
factors. Physical half-word source insertions and reflection/Wick
spin/color phases still need binding (including grade premise and
repeated-slot contact terms); even strictly separated words require the
exact field adapter. No naked gauge-coordinate function is asserted
physical. Actual heat/mass auxiliary-vs-overlap comparison, fixed t then
common cutoff N→∞ then t→∞, shared subtraction and positive global
normalization remain explicit source obligations. No division by
gauge-dependent heat amplitude, no sector-wise normalization, no
assertion of finite overlap RP, no transfer from signed magnetic
domination to PSD, and no new construction point.

## Reproducibility

replay.sh checks source/original manifests and the non-mutating provenance
and port-diff checks, then builds ten local modules in a fresh temp
directory with the existing cached owner graph (Lean 4.32, single thread,
trust zero, warnings as errors, no package fetch/build, disk guard).
Axiom reports accept only propext, Classical.choice, Quot.sound, or
no axioms. check_midpoint.py independently computes exact Gaussian-rational
CAR and Fock matrices for 1–3 slots, 15 whole decompositions/corrected
layers, 200 ordered words on both actual grades, and 20 finite-layer
complex quadratic forms. It kills six concrete mutations: same XY block
for removal (one-slot v_x=1,v_y=i gives G_xy=-i,G_yx=i), dropping trace
cancellation, omitting quadratic drift correction, omitting reflected-word
phase, treating repeated-slot contact as zero, and missing complex
coefficient conjugation. These are finite checks, not proof of physical
geometry, weighted Haar integration or cutoff limits.

## Exact native full ordered polynomial receiver (31 December 2026)

Reuse of the original twisted-vacuum donor `Filled.lean`, `Intertwine.lean`, and `Extension.lean`, with only import and `Matrix.Norms.L2Operator` scope adaptation, supplies filled-state word uniqueness and exact polynomial/exponential intertwining. The three original primary donor blobs are `67f5db9…`, `4f318a5…`, and `63bc442…`. `ActualFullPolynomial432.lean` specializes to the literal `bitFermions (splitOcc r)` and `twoSides r`, with full ordered external, mass, heat and initial polynomial factors. Repeated slots retain the CAR contact. No global Fock isometry is assumed.

Independent strict root replay, Lean 4.32.0 / Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`, `--trust=0`: exact original main `NativeCAR432` (b99c37ef6698cda27c669b93798d92cedaa2a892), `NativeFlow432` (da10cca47946902caab21910dcc0b14b8e77afcf), `NativeEndcaps432` (cc5f5c5bc7a6d7b75aea2014966e1b9f09beef4e); plus `Filled432`, `Intertwine432`, `Extension432`, `ActualFullPolynomial432`, all seven EXIT 0. Audit imports the actual full-polynomial theorem, with only `propext`, `Classical.choice`, `Quot.sound`. Independent D01 mathematical acceptance and 21924 finite CAR recursion checks corroborate the specialization. The actual physical lattice full packed H and selected retained history producer are separate and under native registration. No whole Step05 or score change.

The signed-coordinate CAR receiver `ActualSignedPermutationCAR432.lean` was independently replayed with the same pinned environment and `--trust=0` (EXIT 0, two unused section-variable lints only). Exact source SHA256 `76eeb20b4fdae78bfbed4a2ec30e258a895badeebc13bff3df5d0ce14da462f8`; all four `signed_filled`, `signed_quantize`, `signed_old_letter`, `signed_old_polynomial` axioms are standard logical axioms only. This supplies the signed-coordinate change used by the physical midpoint drafts; no complete physical packed H or Step05 claim.

Actual physical even endpair and ordered pair-polynomial receiver strict replay (31 December 2026): `ActualPhysicalEvenEndpair432.lean` SHA256 b2d547ff20a5c5f17c6e3d669e97442a77da35751e7cec358582b93eb5391624 and `ActualPhysicalPairPolynomial432.lean` SHA256 e314996add8c62a7076148db9859f0b15d4f4f2492a4aaae063c0f62fe55dad6 passed the pinned Lean 4.32.0 `--trust=0` replay, both EXIT0. Axiom reports for `reflected_pair_action`, `physical_pair_sum_action`, `packed_pair_terms_eval`, `packed_pair_polynomial_action`, `pullPolynomial_inverse` are only propext, Classical.choice, Quot.sound. One unused section-variable lint in the latter. Actual physical pair roster/polarity and full lattice marked Gram remain source drafts.
