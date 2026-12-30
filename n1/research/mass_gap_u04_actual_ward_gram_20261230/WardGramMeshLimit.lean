import XuGap.WardGramRadial

/-!
# Passage to the exact half exponent
-/

noncomputable section
open Filter Topology
namespace XuGap.WardGram

theorem radial_mesh {F : ℝ → ℝ} {D c : ℝ} (hF : ∀ x, 0 ≤ F x) (hD : 0 ≤ D)
    (h : RadialSlope F D) (hc : D < c) :
    F 1 ≤ Real.exp (c / 2) * F 0 := by
  obtain ⟨b,hb,hc'⟩ := exists_between hc
  have hb' := hD.trans_lt hb
  have hp := sub_pos.mpr hb
  have hq := sub_pos.mpr hc'
  obtain ⟨N,hN⟩ := exists_nat_gt (max (D*b/(b-D)) (b/(c-b)))
  have h₁ := (le_max_left _ _).trans_lt hN
  have h₂ := (le_max_right _ _).trans_lt hN
  have hn : 0 < (N:ℝ) := (by positivity : 0 < b/(c-b)).trans h₂
  have hd : D * (1+b/N) ≤ b := by
    have h₃ := (div_lt_iff₀ hp).mp h₁
    have h₄ : D*b/(N:ℝ) < b-D := (div_lt_iff₀ hn).mpr (by linarith)
    rw [mul_add,mul_one,← mul_div_assoc]
    linarith
  apply (radial_sum hF hD h hb'.le hn hd).trans
  apply mul_le_mul_of_nonneg_right _ (hF _)
  apply Real.exp_le_exp.mpr
  have h₃ := (div_lt_iff₀ hq).mp h₂
  have h₄ : b/(N:ℝ) < c-b := (div_lt_iff₀ hn).mpr (by linarith)
  rw [mul_add,mul_one,← mul_div_assoc,mul_one]
  linarith

theorem radial_gronwall {F : ℝ → ℝ} {D : ℝ} (hF : ∀ x, 0 ≤ F x) (hD : 0 ≤ D)
    (h : RadialSlope F D) : F 1 ≤ Real.exp (D / 2) * F 0 := by
  have hc : Continuous (fun b => Real.exp (b / 2) * F 0) :=
    (Real.continuous_exp.comp (continuous_id.div_const _)).mul continuous_const
  have hm : D ∈ closure (Set.Ioi D) := by rw [closure_Ioi];exact Set.left_mem_Ici
  exact closure_minimal (fun _ hb => radial_mesh hF hD h hb)
    (isClosed_le continuous_const hc) hm

#print axioms XuGap.WardGram.radial_mesh
#print axioms XuGap.WardGram.radial_gronwall

end XuGap.WardGram
