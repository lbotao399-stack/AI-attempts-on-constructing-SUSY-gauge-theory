import TargetThinGluino.Residual

/-! A supply criterion for the paper's NullReference. One family of local equation decompositions works before any subsequence or limiting word is chosen. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open Filter Topology
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {v : X.R} {β' : ℕ → ℕ → ℝ} {t : ℕ → ℕ}
theorem null_reference
    {ref : (Paper.Field → ℂ) →ₗ[ℂ] Bare}
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hn : ∀ m, Tendsto (fun n => (K m n : ℝ)) atTop atTop)
    (aX : IsBare X F ι) (h : localSpan F)
    (he : ∀ m u, ∃ t, shrinks p K m t ∧
      ∀ᶠ n in atTop, ∀ U, wilsonWeight (β' m n) c U ≠ 0 → ∀ x,
        X.Φ m n (X.b u) x U - bareField x U (F m n (ref u)) ∈ equationSpace (t n) x U) :
    NullReference X ι c β' ref := by
  intro φ S hφ hS m u
  obtain ⟨t,ht,heq⟩ := he m u
  apply equation_null hc (hp m) (hn m) aX h ht hφ hS
  filter_upwards [heq] with n hq
  intro U hU x
  simp only [map_sub, Pi.sub_apply, aX.field, Pi.zero_apply, sub_zero]
  exact hq U hU x

end
end TargetThinGluino

#print axioms TargetThinGluino.null_reference
