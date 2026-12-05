# Actual sign zero mode as a phase pressure difference; native temperature stability scale

Keep the literal signed two-arc AP curvature–gluino raw Pf coefficient n_m, q_m the actual positive augmented top, physical m and t fixed at their prescribed values for each N, and the true collar. Only for the derivative below vary the Wilson β coefficient on a window comparable to its target β_N. Put E(U)=Σ_p(1−(1/2)Tr U_p), W_β=e^(−βE)w_collar, and Z_±(β)=∫ W_β (±n_m)_+. Thus Z_abs=Z_++Z_− and σ=(Z_+−Z_−)/(Z_++Z_−) is the true orientation imbalance. The prior genuine positive and negative native conditional pilots give open subsets of both signs at the same fixed large N, so Z_±>0; if parameters are outside that pilot regime use the identities on the two-nonzero case. No loop approximation or sign replacement is made.

**Exact zero mode and tilt equation.**
```
 arctanh σ = (log Z_+ − log Z_−)/2,
 d/dβ arctanh σ = (⟨E⟩_− − ⟨E⟩_+)/2,
 d/dβ σ = − Cov_abs(sgn(n_m), E).
```
Here the two phase expectations use the actual respective positive parts, not different gauge dynamics, and ⟨⋅⟩_abs is their actual normalized mixture. This is a signed counterpart of the previous pressure bound: knowing the *sum* Z_abs or its derivatives is insufficient to determine the sign of log Z_+/Z_−. For example, a bound with the right sign and strictly positive integral on ⟨E⟩_−−⟨E⟩_+ from an actual reference β0 with equal phase pressures would prove a genuine mean; no such reference equality or signed energy inequality is asserted.

**Native thermal action tail and stability.** With both normalizations i=top,abs separately, the exact thermal-product upper and original absolute denominator lower yield for each β~log N, uniformly for β/2 by the same proofs,
```
 Z_i(β/2)/Z_i(β) ≤ exp(CV),
 μ_{i,β}[E≥K V/β] ≤ exp[(C−K/2)V].
```
The first assertion follows by bounding the integrand q or |n| by poly(N), retaining 3(V−N³) nonseam independent axial plaquettes for the common β/2 upper, and using the lower β^−(9V+3)/2 exp(−CV) at β; the factor (β/2)^−(9/2)(V−N³) costs O(V)+O(N³ logβ). The second is exact exponential tilting by β/2 under the *same* actual law. Integrating the tail gives μ_{i,β}E≤C'V/β. The earlier thermal roughness gives E≥cV/β outside exp(−c'V) in both laws. Therefore |σ'|≤2⟨E⟩_abs≤CV/β, and |σ(β')−σ(β)|≤CV|log(β'/β)| within the window. If 1−|σ|≥p>0, each phase also has ⟨E⟩_±≤CV/(pβ). Without a lower phase probability one cannot divide by its mass; the estimate on σ itself holds regardless.

**Perturbation of actual fermion terms.** For a smooth simultaneous change s↦(W_s,n_s) at fixed finite cutoff, with no positive-measure zero set or else with appropriate one-sided derivatives at such zeros, Z_±' = ∫_{±n_s>0} W_s [±∂_s n_s ± n_s ∂_s log W_s]. No moving-boundary term survives because the raw coefficient vanishes there. Hence phase-pressure comparison must retain the absolute-source relative derivative ∂_s n_s/n_s along with the Wilson/collar score, and the formula through nodal sets is obtained from the raw expression rather than a bound on an inverse. A fixed-sign estimate on W_s alone does not give ∂_s log Z_+−∂_s log Z_− when the source itself moves.

Scope: a genuine averaged thermal-scale control, exact sign-sector pressure / Schwinger–Dyson zero-mode readout, and stability only on fine O(β/V) temperature shifts. No sign, adaptive separation, gate closure or score follows. No publication or GitHub write.
