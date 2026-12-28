import XuGap.ActualEffectFieldRead
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H)
theorem actualPointRead_zero (v : T.resolution.smooth) (Y : H) (M C : ℝ)
    (_hM : 0 ≤ M) (hC : 0 ≤ C)
    (hApprox : ∀ η ε : ℝ, 0 < η → η ≤ 1 → 0 < ε →
      ∃ (F G : Module.End ℂ T.resolution.smooth)
        (h : ∀ x y : T.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ),
        ‖Y-T.cut 1 (F v)‖≤ε ∧ ‖F v‖≤M+ε ∧
          ∀ t : ℝ, 0 < t →
            ‖compressed (T.cut 1) ((actualFieldGraph T.resolution.smooth F G T.resolution.dense h).effect t)‖≤C*η) :
    Y=0 := by
  let d (n : ℕ) : ℝ := (1+(n:ℝ))⁻¹
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hle (n : ℕ) : d n ≤ 1 := by dsimp [d]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hh (n : ℕ) : ‖Y‖ ≤ d n+Real.sqrt (C*d n)*(M+d n)+d n*‖v‖ := by
    obtain ⟨F,G,h,herr,hF,hQ⟩ := hApprox (d n) (d n) (hd n) (hle n) (hd n)
    have h := actualEffect_field_read T F G h (d n) 1 (C*d n) (hd n)
      (mul_nonneg hC (hd n).le) (hQ (d n) (hd n)) v
    calc
      ‖Y‖ ≤ ‖Y-T.cut 1 (F v)‖+‖T.cut 1 (F v)‖ := by
        conv_lhs => rw [← sub_add_cancel Y (T.cut 1 (F v))]
        exact norm_add_le _ _
      _ ≤ d n+(Real.sqrt (C*d n)*(M+d n)+d n*‖v‖) := add_le_add herr
        (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)) _))
      _ = _ := by ring
  have hlim : Tendsto d atTop (𝓝 0) := by
    simpa [d,one_div,add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.const_mul C)
  have htotal := (hlim.add (hs.mul (hlim.const_add M))).add (hlim.mul_const ‖v‖)
  have htotal' : Tendsto (fun n => d n+Real.sqrt (C*d n)*(M+d n)+d n*‖v‖) atTop (𝓝 0) := by
    simpa using htotal
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htotal' hh) (norm_nonneg _))
#print axioms XuGap.actualPointRead_zero
end XuGap
