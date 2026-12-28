# Scope reviews of the finite lattice inputs

## Distinct internal AI review of the finite lattice inputs

**ACCEPT** for §§1–5 of `gap_lattice_inputs_dec28.md`, blob `186d2067e11d0d1cc5b9d91038dbfe7bb8a3c299`, and the seven new modules in commit `e6a1310785e5388f7e25fa3ba778c00ef1df4910` against `795f3acc99d54d6823a28486dfabe12b4e43889e`, issue #305, PR #1093.

I checked the normalized quaternion Haar product, fundamental trace, unnormalized collar correlation, plaquette orientation and gauge change. Positivity applies to the pure gauge partition. The strict \(1/120\) bound holds wherever the gauge density is nonzero. Continuity extends the non-strict bound to its closure. Complexifying the adjoint action and summing squared fibre bounds gives the \(1/60\) shift commutator estimate independently of volume. The four antiperiodic signs follow Trajectory §1, cancel around a square and exclude fixed vectors of each free shift.

I checked the three local citations and four November source pins at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. An independent calculation matched all 96 entries of the four gamma matrices, chirality and spin intertwiner. I verified all 454 evidence module pins, the seven umbrella additions and the seven saved source copies. The pinned source scans and `verify.py` axiom audit passed for all 132 saved public theorem reports. `git diff --check` passed. I did not rerun Lean.

The quaternion identification with the fundamental doublet is explained in prose. The seven modules establish finite gauge, site-colour and spin ingredients. The full Wilson kernel and overlap construction, oriented Majorana integral with saturated sources, coupled estimates, limits and physical spectral theorem still require proof in the formal application. The evidence diff leaves credited gates and completion unchanged. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
