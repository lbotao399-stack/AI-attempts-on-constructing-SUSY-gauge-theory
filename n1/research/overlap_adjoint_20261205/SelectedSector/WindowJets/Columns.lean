import WindowJets.Principal

/-! The columns have different domains. The numerical estimate on each one uses the same ambient price at the original pair of coordinates. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D : ℝ} {f g : E → ℝ}

variable {U : E → Matrix G G ℝ} {L : Matrix G G ℝ}

variable (h : Family K u t D d ρ m M P U L)

variable (O : NativeWindowRoster G) {v : ℝ} (hv : 0 ≤ v)

omit [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem shift_window (w : E) (i : G) :
    actualLocalGram (U w) O v i = shifted U (O.embed i) v w := by
  simp only [actualLocalGram,shifted,actualWindow,actualWindow,Matrix.submatrix_add,
    Matrix.submatrix_smul,Pi.add_apply,Pi.smul_apply,Matrix.submatrix_one_embedding]

include h hv in
theorem Family.column (i j : G) :
    marked K u (factor M v*t) (K*D)
      (factor M v * inversePrice K d ρ m M P L j i)
      (fun w => actualRtilde (U w) O v j i) := by
  by_cases e : j ∈ O.patch i
  · simp only [actualRtilde,dif_pos e,shift_window]
    exact h.principal (O.embed i) hv ⟨j,e⟩ (O.index i)
  have hm := h.spec.gap.trans h.spec.high
  have r := (factor_pos hm hv).le
  have nn := env_nn (kernel_nn h.spec) (fun a b => add_nonneg (h.price.nn a b)
    (diag_nn hm a b)) K j i
  simp only [actualRtilde,dif_neg e]
  exact fixed 0 (by rw [norm_zero]; exact mul_nonneg r nn)
    (mul_nonneg r h.ht) (mul_nonneg (Nat.cast_nonneg _) h.hd)

include h in
theorem Family.unshifted (i j : G) :
    marked K u t (K*D) (inversePrice K d ρ m M P L j i)
      (fun w => actualRtilde (U w) O 0 j i) := by
  have e : factor M 0 = 1 := by rw [factor,add_zero,div_self (h.spec.gap.trans h.spec.high).ne']
  simpa only [e,one_mul] using h.column O le_rfl i j

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.shift_window
#print axioms XuGap.WindowJets.Family.column
#print axioms XuGap.WindowJets.Family.unshifted
