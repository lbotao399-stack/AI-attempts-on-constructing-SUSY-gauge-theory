# Exact actual full signed physical source on the derived Pauli product Haar density

Native Dot, local only, no GitHub writes/Codex, no mainline score or obstacle registration. Issue #1655 supporting actual owner #1639 source and original #2018. This narrow sibling binds the independently audited `occupied-haar-jacobian` proof (actual normalized one-link Haar plus exact cap/product law) directly to the original target source identity in `occupied-relative-chart/ActualRelativeLogHaar.lean`. No changes to either locked packet.

## Exact verified binding

The prior packet derives `Measure.map (pauliFieldRead N) (logHaar N)=actualPauliProductHaar N`, where actualPauliProductHaar is the finite product over the actual free-link index of restricted Lebesgue measures with density sinc(|x|)²/(2π²) on the exact closed source cap. The prior relative-chart packet derives the original actual target latticeIntegral and correlation in logHaar N, still the same Wilson action, coarse kernel, physical source and signed total nonzero vacuum.

This sibling writes the exact Hermitian Pauli coordinates back as H=∑ x_j σ_j, then uses prior `logHaar_traceless_small` and `pauliMat_read` to show this is an a.e. inverse of the prior Pauli read under the actual logHaar. It reconstructs actual links with the prior expPrincipalField and relativeSlice, not a new gauge field or unrelated exponential. The direct measure transfer uses the actual map measure equality plus Bochner map integral and a.e. inverse, valid with Mathlib's same totalized integral convention. It does not silently assert new analytic integrability/Uniform bounds.

The final physical binding proves:
- actual_pauliSource_integral, the complete actual signed Wilson/Grassmann/Berezin integral on the proven product chart measure, retaining arbitrary Tame source and literal tree-gauge invariance hypotheses as in the earlier exact theorem.
- pauliSource_vacuum_ne, the exact same nonzero signed total denominator.
- actual_pauliSource_expectation, ratio of the actual total joint numerator and vacuum.
- actual_pauliSource_correlation, complete literal latticeCorrelation of arbitrary k, a, beta, valid cutoff c, actual Z, label list l and sampled profile f, with the original quad factor a^(4*k) and literalRenormWord.

The bare product measure is independent of V. The interacting Wilson/fermion weight does not factorize. No per-field division, no modified measure, no normalized selected covariance, no uniform constrained Hessian or gap, Gaussian/flag/forest estimate, cross-scale normalization or full Step progression is asserted. The genuine next analytic wall is the actual constrained local stationary/Hessian/weighted forest producer in the original ratio-two source, not another finite-coordinate transformation.

## Pins

See DEPENDENCY_LOCKS.txt and prior locked source provenance. Original PR #2018 `bc16f7abbce8c20756d587156405f5a2a6a8928b`; owner #1639 `6bd1efd2caecae8fc69281ea92b8634e07bde2ed`; Lean 4.32.0 exact Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. No further Mathlib modules or cache changes are required.

## Replay

One new actual Lean module, strict Lean 4.32.0, one thread, trust=0, warnings-as-errors. Author initial individual compile EXIT0; replay.sh rebuilds only this sibling plus exact audit, checking prior immutable dependency manifests and disk guard. No additional Mathlib build. The nine theorem declarations (physical endpoints and necessary inverse/measurability auxiliaries) are audited, not nine independent headline advances. Independent review separate.
