import WeightedWindows.Vector

/-! Inside its own principal domain the shifted defect vanishes identically. On the complement the shift and the identity entry vanish separately. -/
namespace XuGap.WeightedWindows
noncomputable section
open scoped BigOperators

open WindowJets WickJets Matrix
open ColumnWeights (Endpoints Precision)
open scoped ContDiff
open Filter Topology

variable {G I : Type} {τ : G → ℝ} {Z A R L : Matrix G G ℝ}
    {K N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

open ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {U : E → Matrix G G ℝ} {j : E → G → ℝ} {d : G → G → ℝ}
    {ρ σ β μ M T v r C : ℝ}
    (h : Precision N u t D τ d ρ μ M P T U j L)
    (pos : ∀ w, (U w).PosDef)
    (s : Travel N τ Z) (hv : 0 ≤ v)

include h pos s in
theorem whole (i a : G) :
    marked N u t (N*D*τ i) (price N d ρ μ M P Z L i a)
      (fun w => (U w)⁻¹ i a) := by
  have e : factor M 0 = 1 := by rw [factor,add_zero,div_self (h.floor.trans h.high).ne']
  simpa only [e,one_mul,shifted,actualWindow,Function.Embedding.refl_apply,
    zero_smul,add_zero,Function.Embedding.coe_refl,Matrix.submatrix_id_id]
    using principal h pos s (le_refl 0) (Function.Embedding.refl G) i a

variable (O : NativeWindowRoster G)

include h pos s hv in
theorem defect (i a : G) :
    marked N u t ((D+N*D)*τ a)
      (factor M v * WindowJets.outside O (pay Z L * price N d ρ μ M P Z L) a i)
      (fun w => actualDefect (U w) O v a i) := by
  have hM := h.floor.trans h.high
  have kd := mul_nonneg (Nat.cast_nonneg N) h.rate
  by_cases e : a ∈ O.patch i
  · simp only [actualWindowDefectInside _ (pos _) O v hv i a e,WindowJets.outside,if_pos e,mul_zero]
    exact fixed 0 (le_of_eq (norm_zero)) h.pos.le
      (mul_nonneg (add_nonneg h.rate kd) (s.nn _))
  simp only [WindowJets.exterior O i a e,WindowJets.outside,if_neg e]
  have c : Left N u t (N*D) τ (fun w => actualRtilde (U w) O v)
      (factor M v • price N d ρ μ M P Z L) :=
    fun l k => (column h pos s hv O k l).increase (mul_nonneg kd (s.nn l))
      (mul_le_of_le_one_left h.pos.le (factor_le hM hv))
  have m : Left N u t D τ U L := fun b k => (h.matrix b k).1
  have p := m.multiply c s h.pos.le kd a i
  rw [Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul] at p
  exact p

include h pos s in
theorem zero (i a : G) :
    marked N u t ((D+N*D)*τ i)
      (WindowJets.outside O (pay Z L * price N d ρ μ M P Z L) i a)
      (fun w => actualDefect (U w) O 0 i a) := by
  have e : factor M 0 = 1 := by rw [factor,add_zero,div_self (h.floor.trans h.high).ne']
  simpa only [e,one_mul] using defect h pos s (le_refl 0) O a i

end
end XuGap.WeightedWindows
#print axioms XuGap.WeightedWindows.whole
#print axioms XuGap.WeightedWindows.defect
#print axioms XuGap.WeightedWindows.zero
