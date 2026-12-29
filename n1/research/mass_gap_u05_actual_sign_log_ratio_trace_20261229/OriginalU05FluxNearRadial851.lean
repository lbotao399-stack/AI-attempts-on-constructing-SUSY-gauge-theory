import XuGap.OriginalU05FluxFarIntegral851
open MeasureTheory Set
namespace XuGap.NativeSchwartz
theorem originalU05FluxNearRadial851 (s ε : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (he : 0 ≤ ε) :
    (∫ r in (0:ℝ)..1, r^3/(s^2+r^2)^((7+ε)/2:ℝ)) ≤ (2:ℝ)*s^(-3-ε:ℝ) := by
  let p := (7+ε)/2
  have hp : 0 ≤ p := by dsimp [p];linarith
  let f := fun r : ℝ => r^3 / (s^2+r^2)^p
  have hden (r : ℝ) : 0 < (s^2+r^2)^p := Real.rpow_pos_of_pos (by positivity) _
  have hf : Continuous f := by
    apply (continuous_id.pow 3).div
    · exact (continuous_const.add (continuous_id.pow 2)).rpow_const (fun r => Or.inl (by positivity))
    · exact fun r => (hden r).ne'
  have hsmall : ∀ r ∈ Icc (0:ℝ) s, f r ≤ r^3/(s^2)^p := by
    intro r hr
    exact div_le_div_of_nonneg_left (pow_nonneg hr.1 _) (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg r]) hp)
  have hsmall' := intervalIntegral.integral_mono_on (μ:=volume) hs.le (hf.intervalIntegrable _ _)
    (((continuous_id.pow 3).div_const ((s^2)^p)).intervalIntegrable _ _) hsmall
  rw [intervalIntegral.integral_div] at hsmall'
  simp only [id_eq] at hsmall'
  rw [integral_pow] at hsmall'
  simp only [zero_pow (by norm_num : 3+1 ≠ 0),sub_zero] at hsmall'
  have hbig : ∀ r ∈ Icc s 1, f r ≤ r^(-4-ε:ℝ) := by
    intro r hr
    have hrp : 0 < r := hs.trans_le hr.1
    calc
      f r ≤ r^3/(r^2)^p := div_le_div_of_nonneg_left (pow_nonneg hrp.le _)
        (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg s]) hp)
      _ = r^(-4-ε:ℝ) := by
        rw [←Real.rpow_natCast r 3,←Real.rpow_natCast r 2,←Real.rpow_mul hrp.le,←Real.rpow_sub hrp]
        congr 1
        dsimp [p]
        ring
  have hfarp : ContinuousOn (fun r : ℝ => r^(-4-ε:ℝ)) (uIcc s 1) := by
    rw [uIcc_of_le hs1]
    exact continuousOn_id.rpow_const (fun r hr => Or.inl <| ne_of_gt <| hs.trans_le hr.1)
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hs1 (hf.intervalIntegrable _ _) (hfarp.intervalIntegrable) hbig
  have hz : (0:ℝ) ∉ uIcc s 1 := by
    rw [uIcc_of_le hs1]
    exact fun hz => not_le_of_gt hs hz.1
  rw [integral_rpow (Or.inr ⟨by linarith,hz⟩),show (-4-ε:ℝ)+1 = -3-ε by ring,Real.one_rpow] at hi
  have hbnd : (1-s^(-3-ε:ℝ))/(-3-ε) ≤ s^(-3-ε:ℝ) := by
    have hh : (1-s^(-3-ε:ℝ))/(-3-ε) = (s^(-3-ε:ℝ)-1)/(3+ε) := by
      rw [show (-3-ε:ℝ) = -(3+ε) by ring,div_neg]
      ring
    rw [hh]
    apply (div_le_iff₀ (by linarith : 0 < 3+ε)).2
    have hj := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 3+ε by linarith) (Real.rpow_nonneg hs.le (-3-ε))
    rw [mul_one] at hj
    linarith
  have hratio : s^(4:ℕ)/(s^2)^p = s^(-3-ε:ℝ) := by
    rw [←Real.rpow_natCast s 4,←Real.rpow_natCast s 2,←Real.rpow_mul hs.le,←Real.rpow_sub hs]
    congr 1
    dsimp [p]
    ring
  have hsm : s^(3+1:ℕ)/(3+1:ℝ)/(s^2)^p ≤ s^(-3-ε:ℝ) := by
    have hpos : 0 < (s^2)^p := Real.rpow_pos_of_pos (by positivity) _
    calc
      _ ≤ s^(4:ℕ)/(s^2)^p := div_le_div_of_nonneg_right (by
        norm_num
        exact div_le_self (pow_nonneg hs.le _) (by norm_num)) hpos.le
      _ = _ := hratio
  change (∫ r in (0:ℝ)..1, f r) ≤ (2:ℝ)*s^(-3-ε:ℝ)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s 1)]
  linarith [hsmall'.trans hsm,hi.trans hbnd]
#print axioms originalU05FluxNearRadial851
end XuGap.NativeSchwartz
