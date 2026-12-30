# Cubic-rest symmetry projection of the unresolved finite bare K–S pilot

26 December 2026 UTC, Li Botao, operator; OpenAI Dot. Research-only finite postprocessing of the two archived NPZ numerical diagnostics. No physical Ward normalization or score claim.

Use the actual two-row centered field-order matrices of the previous pilot, six curvature planes times four gluino spin slots, with the native Euclidean gamma basis. C^{-1}=diag(ε,−ε), ε_{+-}=+1. Write γ(F)=Σ_{i<j} γ_iγ_j F_ij and f_ab=(γ(F)C^{-1})_{ab} in the plus block; this matrix is symmetric. Define a *bare* highest-spin K as the symmetric f_(ab X_c), not just a row with an unspecified contraction. Let S_{μa} be the bare Noether stencil γ(F)γ_μ X. Define J^bare_{b dot d a}=t^μ_{b dot d} S_{μa}, t^μ=γ_μ C^{-1}; in the rest frame symmetrize all three indices, identifying the two spinor frames by γ_4. The result eliminates spin-one-half components of the vector spinor and is not the independently fitted physical J. No division by the massless Pfaffian is introduced: the archived primary positive-bridge ratios are retained.

The sites at the same spatial point and temporal separation in 2^4 and 2^3×6 are preserved by the proper spatial cube rotations, with the same all-axis antiperiodic spin structure. Both three-spinor symmetric tensors transform in the spin-3/2 representation. Under the double cover of the cube this representation remains irreducible: the exact commutant of the two π/2 rotations about axes 1 and 3 has rank 15 in the 16-dimensional endomorphism space. In the normalized symmetric weight basis (binomial factors sqrt(1),sqrt(3),sqrt(3),sqrt(1)), the invariant pairing is E_{ij}=(-1)^i δ_{i+j,3}, i,j=0,...,3. The one-dimensional invariant coefficient of a field-order K–S matrix A is therefore Σ conjugate(E_ij) A_ij/4. Exact cubic commutant and invariant pairing check, direct stencil-row covariance checks on the generators, chirality support and symmetric curvature check are in check_overlap_np_cubic_reader_dec26.py. The symmetry reduction is exact for the finite ensemble expectation with those bare sources; it is not a claim of continuous spacetime covariance of any independently fitted field.

The raw numerical frames are demonstrably symmetry-unbalanced. Postprocessing the same five retained samples per chain with their actual bridge weights gives:

| finite geometry | chain | invariant bare coefficient (real part) | maximum within-chain deviation of projected values | non-invariant norm of full mean |
|---|---:|---:|---:|---:|
| 2^4 | 361 | -8.38887e-15 | 1.43892e-14 | 3.60978e-14 |
| 2^4 | 913 | 5.02457e-16 | 4.59987e-15 | 2.55783e-14 |
| 2^3×6 | 361 | -3.37356e-11 | 6.26130e-14 | 8.96902e-10 |
| 2^3×6 | 913 | +2.03192e-10 | 1.00829e-10 | 6.69557e-10 |

Imaginary components round to numerical zero in this run. The difference between projected chain means is 8.89133e-15 and 2.36927e-10 respectively. In the longer geometry the two projected means even have opposite sign. Invariant averaging reduces the tensor noise but does not repair the severe equilibration and sampling problem; the first chain's tiny internal variation emphatically is not a trustworthy uncertainty. No finite-volume expectation or physical v/kappa is inferred. The non-invariant tensor norm is a useful run diagnostic, not a rigorous mixing bound. In future, average over lattice translations as well as cubic rotations with actual AP signs and source placements; require multiple equilibrated starts, the complete mixed physical flow normalization, separated smooth support and matched Ward defect before evaluating the one-loop benchmark.

The checker reads the two unchanged archived NPZ files adjacent to it (or an explicit OVERLAP_NP_DATA_DIR). It does not regenerate samples or alter the input. Finite algebra/deterministic postprocessing only.

Independent review: exact archive SHAs checked, actual 24 proper cube rotations generated with spin lifts and direct averaged U A U^T agrees with E projection to 6.1e−25; independent numerical gauge-pilot reviewer verified row chirality and frame covariance. Both confirmed the spatial AP spin lift and raw observable interpretation.
