# Independent native Astra mathematical/source review — ternary cylindrical alias reduction

Reviewer: native ChatGPT Astra proof_audit, separate from the parent and astra_measure derivation. Input PR303 33dcfc3fe0ae29be426856b6d309d2789ede3bea. PASS for actual selected strict-subpole masses and declared growing-box geometry. This is not a different-model-family score review.

- Reviewed native PR53 548321c0d44bf166c895ad11d69bf25978425a54 critical_mass_subpole_signed_chessboard.md (1)–(5): arbitrary compatible sqrt(beta)<=L<=2sqrt(beta), N/L even. Sorted {3^j,2*3^j} ratios 2 and 3/2; eventual divisor and even quotient on N=36*3^(2n). Native bounds depend on N, margin, not physical P.
- Source audit subpole_bare_scalar_angles.md B2–B4 blob 68f56cf5, mass_selected_variance.md 6e375e82, scalar_spectral_tail.md 6533adfd, frozen_loop_rotation.md 06d8a735. Local return and trace density uniform N; actual common mass selection unchanged. For fixed compact F anchor Taylor count O(a^-4) rather than V; direct loop moment bound uniform, rare N powers paid with N=O(a^-2). True complete allAP Hessian analytic high axial lines, not gauge qpoly Stieltjes. No extension to the owner's m=0.
- Transverse proper 3D signed permutation invariant Taylor jets through degree 3: linear/cross killed by double flips, only possible cubic xyz then killed by compensated transposition, Hessian scalar and trace cancels. All t derivatives inherit vanishing. Uniform P^-4 Fourier normalizer cancels physical grid summation O(P^4); near tube cost rho^4, far all transverse jets identically zero for every t. Tensor interpolation only three high coordinates at fixed actual low-axis k; polynomial coefficients may depend on low k, but each partial Fourier moment is exactly zero. Tail with Y=rho delta/a and exponent 3−s arbitrarily small after p then s. Direct loop superpoly for tube-excluded support. Geometry index3, guarded unwrapped reindex only; R not finite torus auto. Dense-generation angle and Lie algebra check.
- Distinct source-scope inspection by fresh_scope_audit: latest Dec7 Issue270 equation contacts/positive time evolution only bounded spatial cylinder and balanced source family on bare-zero joint sequence; ordinary surplus and angular stress with scalar marks still unbounded. No use of that limit or overlap law in the proof. The new growing P matches geometry, not mass or hierarchy. The full matched angular dynamical difference remains unproved.

Parent executed actual Lean and exact replay:
```
python3 d06_ternary_alias_r72/check_ternary_alias.py
cd lean-tools/audit
PATH="$ROOT/lean-tools/lean-4.36.0-linux/bin:$PATH" lake env lean -t0 -DwarningAsError=true "$ROOT/d06_ternary_alias_r72/TernaryAliasAlgebra.lean"
```
74,658 exact integer/rational reflection, alias residues, 24-member transverse invariant and tiling controls. First strict Lean run caught unused variable warnings, removed the two unused parameters; final exit0, 10 declarations no warnings or sorryAx. All standard propext/Classical.choice/Quot.sound or subset; alias_nonzero no axioms. The checks are finite algebra, not formal proof of the analytic estimates. No Codex.
