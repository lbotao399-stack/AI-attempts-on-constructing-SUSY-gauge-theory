# Independent native Astra scope review — rational alias reduction

Reviewer: native ChatGPT Astra proof_audit, separate from fresh_scope_audit derivation and parent replay. Input PR303 b81e444d205950163fb608cefe95b95ea093f5cd. PASS at stated scalar selected strict-subpole scope, with explicit guard restriction. Not a human or different-model-family scoring review and no milestone regrade.

- Read actual scalar_spectral_tail.md blob 6533adfd699511f8d270b5ea3ea1d3828ce4f724 Eq(1),(2), mass_selected_variance.md blob 6e375e82bda22bd6461ccc709a09c4aae4006424 §§2–3, near_angular_window.md blob 42dd68ec970da91dcce4d638c9515416465b43cd §1. Positive static measure total is bounded at all transverse frequencies on the SAME selected masses, or actual linear average. AllAP symmetry supplies every axis; gauge qpoly alone not asserted Stieltjes.
- Separate interpolation axes telescope on actual grid only; uniform derivative bounds from high-coordinate spectral denominator. Polynomial envelope and full integer Fourier pairing exact, no need to pretend frequencies unalias inside torus. Jets of shrinking-cutoff test vanish; low error and tail with Y=rho delta/a, p then s, arbitrary fixed a-power after physical price. Direct loop exponential at d>=T and diagonal contact zero. Near O(beta^-4eta) as prior angular average.
- Geometry: H Gamma=Gamma, R Gamma=S Gamma, all 13 nonzero chars all-high, cos angle 11/14 gives irrational rotation, conjugated generators span so(4). Critical correction retained: R NOT a well-defined map of finite sublattice quotient by NZ^4 just from 14|N. Reindex only centered unwrapped representatives in guarded ball radius<P/2; no imposed rotated seams. Dense generation is conditional on an existing continuous distributional limit or quantitative equicontinuity.
- Actual remaining difference C_N(h)−C_N(Rh) not estimated. No general norm decrease from averaging or independent regenerated law. No full angular or D06 completion.

Parent ran in actual Lean 4.36 environment:
```
python3 d06_rational_alias_r69/check_rational_alias.py
cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/d06_rational_alias_r69/RationalAliasAlgebra.lean"
```
46,272 exact geometry/residue/interpolation controls; 8 strict Lean declarations, exit0, no warnings/sorryAx. norm_normal, angle_cosine, reflected_norm, span_sign_x/y/z standard propext/Classical.choice/Quot.sound; transformed_dot propext/Quot.sound; alias_nonzero no axioms. These verify finite algebra, not the analytic Fourier and spectral proof.

The other native Astra lane astra_measure established bounded conditional projection onto exact scalar multipoles on rational blocks (orthogonal squared source approximation, no original retained-field comparison). Not relied on here and not a substitute for matched covariance. No Codex.
