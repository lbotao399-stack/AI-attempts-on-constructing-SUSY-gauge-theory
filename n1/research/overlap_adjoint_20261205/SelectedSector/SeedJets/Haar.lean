import SeedJets.Volume

/-! The normalized probability-Haar density has no linear term. Its compact smooth extension is unit bounded and agrees throughout a strict collar of the compulsory chart. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 HeldChart Matrix NormedSpace Filter Topology MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator ContDiff ENNReal

open ProtectedIntegral (cutoff)
open FrozenLog (square)

theorem linear_zero : fderiv ℝ jac 0 = 0 := by
  have h : IsLocalMax jac 0 := by
    filter_upwards [jac_agrees] with x hx
    change jac x ≤ jac 0
    rw [jac_one,hx]
    exact (le_abs_self _).trans (volume_le _)
  exact h.fderiv_eq_zero

theorem margin_exists : ∃ d : ℝ, 0 < d ∧ ∀ x : Fin 3 → ℝ, ‖x‖ ≤ 2*d → admissible x := by
  obtain ⟨d,hd,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp admissible_near
  exact ⟨d/2,half_pos hd,fun x hx => h (by rw [Metric.mem_closedBall,dist_zero_right]; linarith)⟩

def width := margin_exists.choose

theorem width_pos : 0 < width := margin_exists.choose_spec.1

def haar (x : Fin 3 → ℝ) : ℂ := cutoff width 1 x * (jac x:ℂ)

theorem haar_smooth : ContDiff ℝ ∞ haar :=
  (ProtectedIntegral.smooth _ _).mul (Complex.ofRealCLM.contDiff.comp jac_smooth)

theorem haar_compact : HasCompactSupport haar :=
  (ProtectedIntegral.compact width_pos zero_lt_one).mul_right (f' := fun x => (jac x:ℂ))

theorem haar_unit (x : Fin 3 → ℝ) : ‖haar x‖ ≤ 1 := by
  rw [haar,norm_mul]
  by_cases h : cutoff width 1 x = 0
  · simp [h]
  have m := ProtectedIntegral.inside width_pos zero_lt_one h
  rw [mul_one] at m
  have e := (margin_exists.choose_spec.2 x m).2.2
  rw [Complex.norm_real,Real.norm_eq_abs,e]
  exact mul_le_one₀ (ProtectedIntegral.unit _ _ _) (abs_nonneg _) (volume_le x)

theorem haar_agrees {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (hs : 2*c*t < width)
    {x : Fin 3 → ℝ} (hx : x ∈ tsupport (cutoff c t)) :
    ∀ᶠ y in 𝓝 x, haar y = ((HeldChart.density y / HeldChart.density 0:ℝ):ℂ) := by
  have hk : tsupport (cutoff c t) ⊆ {v | square v ≤ (2*c*t)^2} :=
    closure_minimal (fun v hv => le_of_not_ge fun h => hv (ProtectedIntegral.outside hc ht h))
      (isClosed_le FrozenLog.smooth_square.continuous continuous_const)
  have e : square x < (width*1)^2 := by
    rw [mul_one]
    exact (hk hx).trans_lt (pow_lt_pow_left₀ hs (by positivity) (by decide))
  filter_upwards [FrozenLog.smooth_square.continuous.continuousAt.eventually_lt
    continuousAt_const e] with y hy
  rw [haar,ProtectedIntegral.plateau width_pos zero_lt_one hy.le,one_mul,ratio_eq]

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.linear_zero
#print axioms XuGap.SeedJets.margin_exists
#print axioms XuGap.SeedJets.width
#print axioms XuGap.SeedJets.width_pos
#print axioms XuGap.SeedJets.haar
#print axioms XuGap.SeedJets.haar_smooth
#print axioms XuGap.SeedJets.haar_compact
#print axioms XuGap.SeedJets.haar_unit
#print axioms XuGap.SeedJets.haar_agrees
