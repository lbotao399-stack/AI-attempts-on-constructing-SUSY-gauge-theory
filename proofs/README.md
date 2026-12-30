# Where the proofs are

Written by `paper/flagship/proof_index.py` from the [article](../paper/flagship/main.pdf); do not edit by hand.
A statement without an entry is proved in the article itself.

- `proofs/`: proofs written for the article, one file per topic
- `n1/research/overlap_adjoint_20261205/`: the proof notes of the construction
- `formal/overlay/`: Lean proofs

## 2. The Gaussian theory at every scale

| Statement | Complete proof |
|---|---|
| Proposition 2.3 (One step in a slowly varying gauge field) | [proof for a constant index](../n1/research/overlap_adjoint_20261205/overlap_occupied_curvature_dec24.md); [proof for a growing index](../n1/research/overlap_adjoint_20261205/overlap_schedule_bands_dec26.md) |
| Lemma 2.4 (Linear renormalization of the gauge field) | [proof of the linear flow](../proofs/gauge/linear-flow.md) |
| Theorem 2.6 (Gap, decay and determinant) | [proof of the gap in a background](../proofs/gauge/fluctuation.md) |
| Theorem 2.7 (Stationary data) | [proof of the stationary history](../n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md); [proof for the gauge determinant](../proofs/gauge/loop.md) |

## 3. Gluino mass, wave function and coupling

| Statement | Complete proof |
|---|---|
| Theorem 3.1 (No gluino mass) | [the index is $2(b_{01}b_{23}+b_{02}b_{13}+b_{03}b_{12})$ modulo $4$](../n1/research/overlap_adjoint_20261205/nonabelian_center_index.md); [`Paper.step11`](../formal/overlay/Paper/Step11.lean) |
| Lemma 3.2 (Response to the wave factor) | [the proof of the wave response](../n1/research/overlap_adjoint_20261205/overlap_occupied_wave_dec24.md); [the proof for one step of the schedule](../n1/research/overlap_adjoint_20261205/overlap_schedule_step_dec26.md) |
| Proposition 3.4 (Coupling) | [the proof of the coupling fit](../n1/research/overlap_adjoint_20261205/overlap_occupied_reset_dec24.md) |
| Lemma 3.6 (Endpoints) | [the proof of the one-loop flow of the gauge field](../proofs/gauge/loop.md); [the proof of the screening sum](../n1/research/overlap_adjoint_20261205/overlap_occupied_screening_dec24.md); [the proof for the schedule](../n1/research/overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md) |

## 4. Local fields and their products

| Statement | Complete proof |
|---|---|
| Proposition 4.3 | [proof of the one-step bound](../n1/research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md); [proof of the cluster form of one step](../proofs/gauge/expansion.md) |
| Theorem 4.4 (Basis of local fields) | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) |
| Theorem 4.5 (Products) | [proof for products of fields](../n1/research/overlap_adjoint_20261205/overlap_schedule_products_dec26.md) |

## 5. The limits and reflection positivity

| Statement | Complete proof |
|---|---|
| Lemma 5.4 | [proof for the two flows](../n1/research/overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md); [proof for the auxiliary evolution](../n1/research/overlap_adjoint_20261205/overlap_gram_heat_dec25.md) |
| Lemma 5.8 | [proof of the bound on the filled torus](../n1/research/overlap_adjoint_20261205/overlap_schedule_limits_dec26.md) |

## 6. The energy of the vacuum

| Statement | Complete proof |
|---|---|
| Proposition 6.1 | [the existence of the maps for all dimensions](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md); [the algebra](../n1/research/overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md); [the positivity of $c$](../n1/research/overlap_adjoint_20261205/overlap_physical_charges_dec25.md) |
| Lemma 6.2 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_sign_dec25.md) |
| Proposition 6.3 | [proof of the index with seams](../n1/research/overlap_adjoint_20261205/nonabelian_center_index.md); [up to their normalization](../n1/research/overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md) |
| Proposition 6.4 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_color_seams_dec30.md) |
| Lemma 6.5 | [proof of the energy theorem](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) |
| Proposition 6.6 | [complete proof](../n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) |
| Theorem 6.7 | [pass to subsequences](../n1/research/overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) |
