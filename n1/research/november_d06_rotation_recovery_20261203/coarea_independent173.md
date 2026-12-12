# R173 independent analytic and scope review

D06 Issue #300 / PR #303, Renko6626, original Wilson–Majorana,
input 77191d4414e52623f41af7b62be738d2ff8e2772. Both are native
ChatGPT Astra internal AI reviewers, not Codex, external human
review or mechanization of the analytic estimates.

**Mass coarea and field-adaptive lane.** Independently derived and
checked the finite-support mass crossing, true Z_t comparison,
adaptive no-log homogeneous average, and fixed-mass Haar orbit
coarea. Reviewed as-read hashes b9a1a3e7f4cd740d26f91d00dd4ec75e5a167449
(adaptive), 139a72dd19fda93e80b4e7c50b1f1936c74e663d
(local mass), ae4ec62b8e954611c7a272f2226bc60860ac4495 (link,
before final clarification of the flow-composition wording).
Checked endpoint cut margins, finite greedy tiling with final
extension only for the fixed-field proof, Kato/ordered eigenvalue
BV integration, the charge-paired small-factor discount, and
true signed normalization under the local perturbation. The
reviewer's independent SymPy replay checked 48 actual Wilson
link blocks and 28 finite-rank characteristic degree fixtures.

**Actual transverse-source lane.** Independently derived and
checked the distinction between nonrelative homogeneous axial
deformation and the exact vanishing of the true transverse
resonant emission on the displayed R172 soft modes. Read
actual_emission_scope173.md 4a2ad6fa1a9d189218cab10873b195ea4b588701.
Independently cross-audited the link proof at the same as-read
ae4ec62b8e954611c7a272f2226bc60860ac4495:
fixed output planes, Wilson spin ranks, Laurent determinant
crossing count, exact Haar change of variables at each exterior,
and preservation of the original mass, seam and normalization.
The lane separately replayed 376 exact spin/color and
axial direction fixtures.

**Latest independent project inputs.** Main at
56b4349af60525a0119a1a8d0c4f198063a95af6 incorporates #454
n1/research/joint65_20261211/wilson_even_response_20261212.md
(actual original Gibbs-state trace-norm mass response controlled
by pressure curvature, including contact), and #456
thermal_mass_response_dec12.md plus averaged_curvature_count_dec12.md
under the same directory. Their same-mass pressure normalized by
V and low-mode count (including a V η/β density remainder
and a clipped-weight exception) do not bound the critical
physical-scale total clipping ratio or the signed Euclidean
density common majorant. The original thermal state result
does not license moving all Euclidean path spectators.
These are other contributors' advances, kept distinct from
this packet. No grades, route or D06 completion inferred.
