# Actual closed-support bare Wilson overlap index: deterministic quadratic plaquette action bound
Signed /root/u10_sector. Primary actual gauge_weight b48862a87ad76d1e70707bb647f582671a73238f §1 (fundamental cap 1/120, adjoint cap 1/60), full Wilson kernel source e0df2c4aea51bad1a8258f4d1d01f2cfa63d50e8 §§2-3 pin donor 986dd35e0c0c930b90b0cd5886fb066ff7126be0, WilsonFrame Gap. All spin/color/sites, AP sign in each of four axes as actual common source. No continuum index theorem or modified gauge weight.

Let T_μ be the actual covariant forward unitary shift in the adjoint representation including the actual real AP seam, T_μ† backward. In the Wilson convention X=W+i∑γ_μ s_μ with s_μ=(T_μ−T_μ†)/(2i), c_μ=(T_μ+T_μ†)/2, W=∑(1−c_μ)−1, Γ chirality, H=Γ X. Equivalent sign/overall H convention has same bound; fix the original negative Wilson mass one. Hermitian Euclidean gamma anticommute and square1, Γ anticommutes with each gamma. The physical overlap sign is sign H, not an inverse Dirac propagator. Actual H²≥λ I, λ=1/2 on the complete closed support (fundamental chord cap 1/120). Write
  H²=A+B,
  A=W²+Σ_μ s_μ² (spin identity),
  B=iΣ_μ γ_μ[W,s_μ]+Σ_{μ<ν}γ_μγ_ν[s_μ,s_ν].
Indeed H²=X†X. Tr_spin B=0, so spin partial trace of H² lower bound gives A≥λI as an exact finite operator. No commuting-shift approximation.

For u≥0 let R=(H²+u²)^−1 and R_A=(A+u²)^−1. The exact resolvent identity twice is
  R=R_A−R_A B R_A+R_A B R_A B R.
In the trace Tr(HR), the first two terms vanish identically: H=ΓW+iΓγ s has at most one gamma besides Γ; B has at most two; R_A spin scalar. Spin trace of Γ times any ordered product of fewer than four gamma vanishes, including repeated-index simplifications. This is an exact cancellation before absolute value, no arbitrary subtraction fit. The spectral integral
  sign H=(2/π)∫_0^∞ H(H²+u²)^−1 du
holds on actual finite matrix (gapped). Rank deviation I=(1/2)Tr sign H (conventional overlap index Tr Γ(1-D) has opposite sign, irrelevant here). By cyclicity the residual trace is Tr[(RH)R_A B R_A B]. Hilbert–Schmidt and trace duality yield
  |Tr(HR)| ≤ ||RH|| ||R_A||² ||B||_HS²
       ≤ (λ+u²)^−5/2 ||B||_HS²,
since |h|/(h²+u²)≤(λ+u²)^−1/2 for |h|≥√λ. Integrate (λ+u²)^−5/2 over u≥0 =2/(3λ²) (tangent or elementary substitution). Thus exactly
  |I| ≤ [2/(3π λ²)] ||B||_HS².

For each true oriented pair of directions μ≠ν and any signs ε,δ∈{±1}, the commutator of T_μ^ε,T_ν^δ is the difference of the two actual ordered corner paths (same destination); multiplying by the inverse of either corner yields actual adjoint plaquette minus identity, based at the actual shifted site/with reversed orientation as appropriate. The real AP seam products coincide on the two corner paths. Thus its exact color-site Hilbert–Schmidt square is the sum over the actual μν plaquettes of ||Ad(U_p)−1||_HS², with site shifts/reversal permutations. For SU2 fundamental eigenvalues e^{±iα}, chord r²=4sin²(α/2); adjoint eigenvalues 1,e^{±2iα}, so ||Ad(U)−1||_HS²=8sin²α≤8r². Put S_{μν}=Σ_{p in μν}r_p², S=Σ_{μ<ν}S_{μν} (each unoriented plaquette once). Each shift commutator HS square≤8S_{μν}. Expanding [s_μ,s_ν] and [c_μ,s_ν] is a sum of four such signed commutators with coefficient absolute1/4; Jensen/triangle gives their HS square≤8S_{μν}. Same-axis [c_ν,s_ν]=0 exactly. Consequently
  Σ_ν ||[W,s_ν]||_HS²≤3 Σ_{ν}Σ_{μ≠ν} ||[c_μ,s_ν]||_HS²≤48 S,
  Σ_{μ<ν}||[s_μ,s_ν]||_HS²≤8 S.
The ten spin matrices γ_μ,γ_μγ_ν in B are Hilbert–Schmidt orthogonal (Tr spin Γ monomial or Clifford trace), each norm square4. Therefore
  ||B||_HS² =4 (Σ_ν||[W,s_ν]||_HS²+Σ_{μ<ν}||[s_μ,s_ν]||_HS²) ≤224 S.
All HS norms of commutators on the right are color-site only, spin factor once. Combining with λ=1/2 gives
  |I| ≤ (1792/(3π)) Σ_p r_p²,
  bare Wilson action β Σ_p (1−Tr U_p/2) = (β/2)Σ_p r_p² ≥ (3π/3584) β |I|.
This is a deterministic genuine action-index inequality on the actual full closed raw support, volume/depth independent, including nontrivial topology. It is not an estimate of normalized index probability: denominator and entropy still matter; it also does not give a phase-independent local extracted scalar. The explicit crude constant is much smaller than the continuum instanton action and cannot pay the requisite physical UV powers. Original bare hard region threshold estimates can use such a positive global action budget only if the appropriate local witness/index assignment is actually registered, not spend global action once per local region. At later clipped levels direct action is linear beyond delayed t, not the same quadratic bare action: this bound does not upgrade their hard costs to β. No score.
