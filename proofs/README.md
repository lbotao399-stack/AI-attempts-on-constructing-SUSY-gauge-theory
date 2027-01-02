# Where the proofs are

Written by `paper/flagship/proof_index.py` from the [article](../paper/flagship/main.pdf); do not edit by hand.
A statement without an entry is proved in the article itself.

- `proofs/`: proofs written for the article, one file per topic
- `n1/research/overlap_adjoint_20261205/`: the proof notes of the construction
- `formal/overlay/`: Lean proofs

## 2. The lattice theory

| Statement | Complete proof |
|---|---|
| Proposition 2.3 (The adjoint representation) | [`Paper.step01`](../formal/overlay/Paper/Step01.lean); [Companion Note C01](../paper/flagship/companions/01-antiperiodic-fourier-modes.pdf); [Companion Note C02](../paper/flagship/companions/02-ginsparg-wilson-cell-averaging.pdf); [Companion Note C03](../paper/flagship/companions/03-hermitian-wilson-hamiltonian-and-overlap-sign.pdf) |
| Proposition 2.7 (Locality) | [Companion Note C04](../paper/flagship/companions/04-exponential-locality-chebyshev-and-dunford-taylor.pdf); [`Paper.step02`](../formal/overlay/Paper/Step02.lean) |
| Proposition 2.9 (Axial identity) | [`Paper.step04`](../formal/overlay/Paper/Step04.lean) |
| Lemma 2.11 | [`YM.CF.Index.Section.clutch_turn`](../formal/overlay/YM/CF/Index/Clutch.lean) |
| Lemma 2.13 | [`Paper.step04`](../formal/overlay/Paper/Step04.lean) |
| Proposition 2.14 (Pfaffian) | [`Paper.step03`](../formal/overlay/Paper/Step03.lean) |
| Proposition 2.16 (Exact identities) | [`Paper.step04`](../formal/overlay/Paper/Step04.lean); [`Paper.link_identity`](../formal/overlay/Paper/Variation.lean) |

## 3. Integrating out one scale

| Statement | Complete proof |
|---|---|
| Definition 3.1 (Average of the gauge field) | [proof of uniqueness and analyticity of the minimizers](../proofs/gauge/predictor.md) |
| Proposition 3.8 (Transfer determinant) | [proof of the transfer determinant](../n1/research/overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md) |
| Theorem 3.9 (Exact composition) | [`Paper.step06`](../formal/overlay/Paper/Step06.lean) |

## 4. The Gaussian theory at every scale

| Statement | Complete proof |
|---|---|
| Proposition 4.3 (One step in a slowly varying gauge field) | [path of projections](../proofs/matter/filter.md); [proof of the transfer in a curved field](../proofs/matter/filled-states.md); [proof of the kernel bounds](../proofs/matter/kernels.md) |
| Lemma 4.4 (Linear renormalization of the gauge field) | [proof of the linear flow](../proofs/gauge/linear-flow.md) |
| Theorem 4.6 (Gap, decay and determinant) | [proof of the gap in a background](../proofs/gauge/fluctuation.md) |
| Theorem 4.7 (Stationary data) | [proof of the stationary history](../n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md); [proof for the gauge determinant](../proofs/gauge/loop.md) |

## 5. One integration step with interaction

| Statement | Complete proof |
|---|---|
| Introduction to the section | [list of inputs of the complete proofs](../proofs/SOURCES.md) |
| Theorem 5.3 (One integration step) | [proof for the minimizer](../proofs/gauge/predictor.md); [proof for the fluctuation form](../proofs/gauge/fluctuation.md) |
| Proposition 5.5 (Logarithm of a dilute gas) | [exact form of the expansion](../proofs/gauge/expansion.md) |
| Proposition 5.6 (Large fields) | [proof of the energy bound near rough fields](../proofs/gauge/rough.md); [proof for regions of large fields](../n1/research/overlap_adjoint_20261205/overlap_occupied_regions_dec24.md); [proof of the cluster bounds](../proofs/gauge/expansion.md) |
| Proposition 5.7 (Generated terms) | [proof for the low orders](../proofs/gauge/loop.md); [proof of the generated terms](../n1/research/overlap_adjoint_20261205/overlap_occupied_generated_dec24.md); [proof of the mixed terms](../n1/research/overlap_adjoint_20261205/overlap_occupied_mixed_dec24.md) |
| Theorem 5.8 (Inherited corrections contract) | [proof for the minimizer](../proofs/gauge/predictor.md); [proof for two slots](../proofs/matter/filled-states.md); [proof for the scalars](../proofs/gauge/expansion.md) |
| Lemma 5.9 (The bare density) | [proof for the plaquette density](../proofs/gauge/expansion.md); [proof for the gluino state](../n1/research/overlap_adjoint_20261205/overlap_occupied_startup_dec24.md); [proof of the step with a growing index](../n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md) |

## 6. Gluino mass, wave function and coupling

| Statement | Complete proof |
|---|---|
| Theorem 6.1 (No gluino mass) | [the index is $2(b_{01}b_{23}+b_{02}b_{13}+b_{03}b_{12})$ modulo $4$](../n1/research/overlap_adjoint_20261205/nonabelian_center_index.md); [`Paper.step11`](../formal/overlay/Paper/Step11.lean) |
| Lemma 6.2 (Response to the wave factor) | [the proof of the wave response](../n1/research/overlap_adjoint_20261205/overlap_occupied_wave_dec24.md); [the proof for one step of the schedule](../n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md) |
| Proposition 6.4 (Coupling) | [the proof of the coupling fit](../n1/research/overlap_adjoint_20261205/overlap_occupied_reset_dec24.md) |
| Lemma 6.6 (Endpoints) | [the proof of the one-loop flow of the gauge field](../proofs/gauge/loop.md); [the proof of the screening sum](../n1/research/overlap_adjoint_20261205/overlap_occupied_screening_dec24.md); [the proof for the schedule](../n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md) |

## 7. The partition function

| Statement | Complete proof |
|---|---|
| Lemma 7.2 | [the proof of the lower bound](../proofs/matter/limits.md) |
| Lemma 7.3 (Small tori) | [the proof of the lower bound](../proofs/matter/limits.md) |
| Lemma 7.4 | [the proof of the lower bound](../proofs/matter/limits.md) |

## 8. Local fields and their products

| Statement | Complete proof |
|---|---|
| Proposition 8.3 | [proof of the one-step bound](../proofs/matter/limits.md); [proof of the cluster form of one step](../proofs/gauge/expansion.md) |
| Theorem 8.4 (Basis of local fields) | [complete proof](../proofs/matter/limits.md) |
| Theorem 8.5 (Products) | [proof for the joining terms](../proofs/matter/limits.md); [proof for products of fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md) |

## 9. The limits and reflection positivity

| Statement | Complete proof |
|---|---|
| Lemma 9.3 | [proof for the two flows](../proofs/matter/limits.md) |
| Lemma 9.7 | [proof of the bound on the filled torus](../proofs/matter/limits.md) |

## 10. Quantum equations of motion and the breaking of supersymmetry

| Statement | Complete proof |
|---|---|
| Proposition 10.1 (Equations of motion) | [proof of the separated field equations](../n1/research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md) |
| Proposition 10.2 (Displacement identity) | [derivation of the lattice stress insertion](../n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md) |
| Lemma 10.5 (One step) | [proof of the one-step bounds for odd fields](../n1/research/overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md); [construction of renormalized fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) |
| Proposition 10.6 (Free fields at short distance) | [proof of the short-distance comparison](../n1/research/overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md) |
| Theorem 10.7 (The breaking disappears) | [proof of the vanishing of the breaking](../n1/research/overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md) |
| Theorem 10.8 (Quantum equations of motion) | [proof of the renormalized field equations](../n1/research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md) |

## 11. Supercurrent, stress tensor and their anomalies

| Statement | Complete proof |
|---|---|
| Proposition 11.1 (The flux around a field) | [proof that fluxes are local fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) |
| Theorem 11.2 (Supercurrent) | [normalization of the supercurrent](../n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md); [proof for the limit theory](../n1/research/overlap_adjoint_20261205/overlap_physical_current_normalization_dec26.md); [construction of the current multiplet](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md); [proof](../n1/research/overlap_adjoint_20261205/overlap_physical_current_line_dec26.md) |
| Theorem 11.3 (Stress tensor) | [construction of the current multiplet](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md); [uniqueness proof](../n1/research/overlap_adjoint_20261205/overlap_joint_stress_freedom_dec27.md); [extension to all fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) |
| Proposition 11.4 (Short-distance behaviour) | [proof of the logarithm](../n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md); [comparison of the two sets of fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md) |
| Theorem 11.5 (Anomaly) | [details](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md); [proof of the trace identity](../n1/research/overlap_adjoint_20261205/overlap_trace_action_dec26.md) |
| Proposition 11.6 (The naive current) | [analysis of the parts of the breaking](../n1/research/overlap_adjoint_20261205/overlap_schedule_regulator_parts_dec27.md) |
| Theorem 11.7 (Contact terms) | [construction](../n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md); [limits](../n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md); [complete proof](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) |

## 12. The energy of the vacuum

| Statement | Complete proof |
|---|---|
| Proposition 12.1 | [proof](../n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md); [extension to all fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md); [construction of the algebra](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) |
| Lemma 12.2 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md) |
| Proposition 12.3 | [proof of the index with seams](../n1/research/overlap_adjoint_20261205/nonabelian_center_index.md) |
| Proposition 12.4 | [complete proof for one step](../n1/research/overlap_adjoint_20261205/overlap_color_seams_dec30.md); [sum over the levels](../proofs/matter/energy.md) |
| Lemma 12.5 | [proof of the energy theorem](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) |
| Proposition 12.6 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md); [proof](../proofs/matter/energy.md) |
| Theorem 12.7 | [proof](../proofs/matter/energy.md); [pass to subsequences](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) |

## 13. Rotations and the theory on Minkowski space

| Statement | Complete proof |
|---|---|
| Proposition 13.2 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_forward_cone_dec26.md); [approximate the local fields of all dimensions](../n1/research/overlap_adjoint_20261205/overlap_schedule_generation_dec26.md) |
| Theorem 13.3 | [proof](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md); [complete proof for $\mathfrak M$](../n1/research/overlap_adjoint_20261205/overlap_rotations_dec26.md); [for all dimensions](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) |
| Theorem 13.5 | [proofs for all dimensions](../n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md); [proof of locality](../n1/research/overlap_adjoint_20261205/overlap_locality_dec26.md) |
| Theorem 13.6 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) |

## 14. Supercharges

| Statement | Complete proof |
|---|---|
| Theorem 14.1 | [(a)](../n1/research/overlap_adjoint_20261205/overlap_closed_adjoint_domains_dec26.md); [(b)](../n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md); [(c)](../n1/research/overlap_adjoint_20261205/overlap_charge_limits_dec26.md); [(d)](../n1/research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md) |
| Proposition 14.2 | [table for the whole multiplet](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) |
| Theorem 14.3 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) |
| Theorem 14.4 | [proof of the logarithm](../n1/research/overlap_adjoint_20261205/overlap_running_witness_dec25.md); [have the same correlations](../n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md); [the argument of (b) for all six bilinears](../n1/research/overlap_adjoint_20261205/overlap_sector_wick_dec26.md) |
