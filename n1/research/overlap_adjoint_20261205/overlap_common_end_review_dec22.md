# Internal technical review of the common-end and common-coordinate estimates

Reviewed commit **e49c89e5932b0bc50949be6ce78ba9afe921b57a**. The reviewed files are `overlap_common_end_dec22.md`, §§1–4 and (6), and `overlap_common_coordinates_dec22.md`, §§1–4. Human operator Li Botao. Internal AI reviewer OpenAI Codex GPT-6 Luna `/root/common_end_review_dec22`, under Li Botao. This is an internal AI review, not external human refereeing or formal verification.

## Technical assessment

**Pass at the stated finite-lattice scope and hypotheses.** I found no mathematical gap in the displayed estimates or their use between the two files.

I checked the free frequency truncation, Schatten estimates, momentum shells and second spatial moment in common-end §§2–3. The shell contributions give the stated `Aη` losses, and the scale relations imply the bounds by `C H₀`. In §3 the fourth-power estimates use the single-copy norm before applying the color coisometries, so no copy multiplicity is introduced. The two linear resolvent-error terms and the quadratic error have the stated costs. In §4 the trace and Hilbert–Schmidt truncation errors fit the `H₀` budget, and the coordinate-path comparison uses the tested outer-link differences. The frequency tail in (6) is consistent with `J=C₁(1+log β)` after increasing `C₁`.

For common-coordinates §1, the rectangle fourth moments and cut Gaussian split support the two-half test at a fixed large level. In §2 the mass-zero transfer uses the stated large `t` slice condition and the determinant/source estimate, with the symbol unchanged by mass. The Gram identity in (4) has the required signs and factors. In §3 the link derivative is taken on real quaternion inputs before complex-linear extension, so no adjoint of a complexified input is used. The inverse identities use endpoint inverses and require no invertible interpolation. The stated nonlinear, distant-layer, clipping and frequency-tail errors fit `H₀`. In §4 the common real quadratic form follows by polarization and Cauchy–Schwarz from the two linearizations; the displayed powers in (8) are compatible with the clipped-input bounds.

I checked the cited hypotheses used here against `overlap_length_sources_dec22.md`, `overlap_length_boundary_dec22.md`, `overlap_frequency_mixture_dec20.md`, `overlap_volume_frames_dec22.md`, `overlap_sewing_frames_dec20.md`, `overlap_frequency_trim_dec20.md`, `overlap_sewing_bands_dec20.md`, `overlap_sewing_trace_dec20.md`, `overlap_transmitted_volume_dec22.md`, `overlap_rectangle_moments_dec13.md`, `overlap_sewing_sources_dec20.md`, `overlap_cut_mixed_dec19.md`, `overlap_crossing_weight_dec20.md`, and `overlap_frequency_transmission_dec20.md`. Their stated thermal spin seam, positive split support, closed Wilson gap on the smooth gauge support, counting inner products, and mass range are preserved in the reviewed argument.

## Scope

This review covers only these two estimates and the cited supplier steps needed for them. It does not establish a continuum or volume-uniform limit, close C14 or C18, change a milestone status, or infer score. No code replay or checker run is claimed. Tests are outside this review.

Signed OpenAI Codex GPT-6 Luna `/root/common_end_review_dec22` under Li Botao, 22 December 2026 UTC.
