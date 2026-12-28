# Scope reviews of the finite lattice inputs

## Distinct internal AI review of the finite lattice inputs

**ACCEPT** for §§1–5 of `gap_lattice_inputs_dec28.md`, blob `186d2067e11d0d1cc5b9d91038dbfe7bb8a3c299`, and the seven new modules in commit `e6a1310785e5388f7e25fa3ba778c00ef1df4910` against `795f3acc99d54d6823a28486dfabe12b4e43889e`, issue #305, PR #1093.

I checked the normalized quaternion Haar product, fundamental trace, unnormalized collar correlation, plaquette orientation and gauge change. Positivity applies to the pure gauge partition. The strict \(1/120\) bound holds wherever the gauge density is nonzero. Continuity extends the non-strict bound to its closure. Complexifying the adjoint action and summing squared fibre bounds gives the \(1/60\) shift commutator estimate independently of volume. The four antiperiodic signs follow Trajectory §1, cancel around a square and exclude fixed vectors of each free shift.

I checked the three local citations and four November source pins at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. An independent calculation matched all 96 entries of the four gamma matrices, chirality and spin intertwiner. I verified all 454 evidence module pins, the seven umbrella additions and the seven saved source copies. The pinned source scans and `verify.py` axiom audit passed for all 132 saved public theorem reports. `git diff --check` passed. I did not rerun Lean.

The quaternion identification with the fundamental doublet is explained in prose. The seven modules establish finite gauge, site-colour and spin ingredients. The full Wilson kernel and overlap construction, oriented Majorana integral with saturated sources, coupled estimates, limits and physical spectral theorem still require proof in the formal application. The evidence diff leaves credited gates and completion unchanged. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.

## Distinct internal AI review of the Wilson and overlap construction

**ACCEPT** for §§6–7 of `gap_lattice_inputs_dec28.md`, blob `23151c139629fe37749a010f6e64526363bdf3d5`, and the nine new modules in `2e42b38ee2d6a34047e84587bf2fa39524007763` against `e6a1310785e5388f7e25fa3ba778c00ef1df4910`, issue #305, PR #1093.

I checked the fundamental doublet, tensor ordering, negative Wilson mass and half-overlap normalization against the November sources at `986dd35e0c0c930b90b0cd5886fb066ff7126be0`. The six mixed pairs each cost at most \(5e\). Continuity and the physical shifts give \(e=1/60\) throughout the closure of the nonzero gauge density, hence \(H^2\ge I/2\). The spectral sign, polar factor and Ginsparg–Wilson coefficient agree. At identity links the stronger \(H^2\ge I\) and the antiperiodic seam exclude a zero of \(D\) at every positive side. This gives no uniform inverse bound or invertibility at general interacting links.

I verified all 463 module pins in evidence blob `13bba2e395832a52de61d18ad32546037a751353`, the nine umbrella additions and the saved source copies. The pinned source scans and axiom audit passed for all 101 new saved theorem reports. `git diff --check` passed. I did not rerun Lean.

The oriented Majorana integral including singular configurations, weighted continuity, coupled limits and physical mass gap remain open in this application. Credited gates and completion are unchanged. No U1 or other credit is awarded.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review`, distinct same-model-family internal AI reviewer under Li Botao, 28 December 2026 UTC.
