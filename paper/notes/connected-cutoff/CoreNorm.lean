import HiddenCompare
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Stability of the normalized six-face integral -/

set_option autoImplicit false
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
open scoped ENNReal
noncomputable section

variable {f g : SU2 → ℝ}

theorem faceSixthNorm_abs (f : SU2 → ℝ) :
    faceSixthNorm (fun h => |f h|) = faceSixthNorm f := by
  simp only [faceSixthNorm, (show Even (6 : ℕ) from ⟨3, rfl⟩).pow_abs]

theorem faceSixthNorm_eq_lpNorm (hf : AEStronglyMeasurable f haar) :
    faceSixthNorm f = lpNorm f 6 haar := by
  have hp : (6 : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans Nat.one_lt_ofNat).ne'
  rw [faceSixthNorm, lpNorm_eq_integral_norm_rpow_toReal hp ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
    (show Even (6 : ℕ) from ⟨3, rfl⟩).pow_abs]

theorem faceSixthNorm_const_smul (c : ℝ) (hf : MemLp f 6 haar) :
    faceSixthNorm (c • f) = |c| * faceSixthNorm f := by
  rw [faceSixthNorm_eq_lpNorm (hf.const_smul c).1, faceSixthNorm_eq_lpNorm hf.1,
    lpNorm_const_smul]
  change ‖c‖ * lpNorm f 6 haar = _
  rw [Real.norm_eq_abs]

theorem faceSixthNorm_add_le (hf : MemLp f 6 haar) (hg : MemLp g 6 haar) :
    faceSixthNorm (f + g) ≤ faceSixthNorm f + faceSixthNorm g := by
  rw [faceSixthNorm_eq_lpNorm (hf.add hg).1, faceSixthNorm_eq_lpNorm hf.1,
    faceSixthNorm_eq_lpNorm hg.1]
  exact lpNorm_add_le hf (le_of_lt Nat.one_lt_ofNat)

theorem faceSixthNorm_reverse (hf : MemLp f 6 haar) (hg : MemLp g 6 haar) :
    |faceSixthNorm f - faceSixthNorm g| ≤ faceSixthNorm (f - g) := by
  rw [faceSixthNorm_eq_lpNorm (hf.sub hg).1, faceSixthNorm_eq_lpNorm hf.1,
    faceSixthNorm_eq_lpNorm hg.1]
  have h₆ : 1 ≤ (6 : ℝ≥0∞) := le_of_lt Nat.one_lt_ofNat
  have h₁ := lpNorm_le_lpNorm_add_lpNorm_sub' (f := f) hg h₆
  have h₂ := lpNorm_le_lpNorm_add_lpNorm_sub (f := g) hf h₆
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

theorem faceSixthNorm_normalize_memLp (hf : MemLp f 6 haar) (hg : MemLp g 6 haar)
    (hp : 0 < faceSixthNorm f) (hq : 0 < faceSixthNorm g) :
    faceSixthNorm (fun h => |f h / faceSixthNorm f - g h / faceSixthNorm g|) ≤
      2 * faceSixthNorm (fun h => |f h - g h|) / faceSixthNorm f := by
  let v := (faceSixthNorm g)⁻¹ • g
  have hv : MemLp v 6 haar := hg.const_smul _
  have hu : faceSixthNorm v = 1 := by
    unfold v
    rw [faceSixthNorm_const_smul _ hg, abs_of_pos (inv_pos.mpr hq), inv_mul_cancel₀ hq.ne']
  have he : (fun h => f h / faceSixthNorm f - g h / faceSixthNorm g) =
      (faceSixthNorm f)⁻¹ • ((f - g) + (faceSixthNorm g - faceSixthNorm f) • v) := by
    funext h
    simp only [v, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    field_simp; ring
  rw [faceSixthNorm_abs (fun h => f h / faceSixthNorm f - g h / faceSixthNorm g),
    faceSixthNorm_abs (fun h => f h - g h), he]
  have hs := hv.const_smul (faceSixthNorm g - faceSixthNorm f)
  rw [faceSixthNorm_const_smul _ ((hf.sub hg).add hs), abs_of_pos (inv_pos.mpr hp),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hp).le
  refine (faceSixthNorm_add_le (hf.sub hg) hs).trans ?_
  rw [faceSixthNorm_const_smul _ hv, hu, mul_one, abs_sub_comm]
  change faceSixthNorm (f - g) + |faceSixthNorm f - faceSixthNorm g| ≤
    2 * faceSixthNorm (f - g)
  linarith only [faceSixthNorm_reverse hf hg]

theorem faceSixthNorm_normalize
    (hp : 0 < ∫ h, f h ^ 6 ∂haar)
    (hf : Measurable f ∧ ∃ C : ℝ, ∀ h, ‖f h‖ ≤ C)
    (hq : 0 < ∫ h, g h ^ 6 ∂haar)
    (hg : Measurable g ∧ ∃ C : ℝ, ∀ h, ‖g h‖ ≤ C) :
    faceSixthNorm (fun h => |f h / faceSixthNorm f - g h / faceSixthNorm g|) ≤
      2 * faceSixthNorm (fun h => |f h - g h|) / faceSixthNorm f := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact faceSixthNorm_normalize_memLp
    (MemLp.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC))
    (MemLp.of_bound hg.1.aestronglyMeasurable D (ae_of_all _ hD))
    (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hq _)

theorem starRatio_compare_raw {N : ℕ+} {β γ : ℝ} {w v : SU2 → ℝ}
    (hp : 0 < ∫ h, hiddenWeight β w h ^ 6 ∂haar)
    (hb : Measurable (hiddenWeight β w) ∧ ∃ C : ℝ, ∀ h, ‖hiddenWeight β w h‖ ≤ C)
    (hn : ∀ h, 0 ≤ hiddenWeight β w h)
    (hp' : 0 < ∫ h, hiddenWeight γ v h ^ 6 ∂haar)
    (hb' : Measurable (hiddenWeight γ v) ∧ ∃ C : ℝ, ∀ h, ‖hiddenWeight γ v h‖ ≤ C)
    (hn' : ∀ h, 0 ≤ hiddenWeight γ v h) (x : Lattice N) (U : GaugeField (N*2)) :
    |starRatio β w x U - starRatio γ v x U| ≤
      12 * faceSixthNorm (fun h => |hiddenWeight β w h - hiddenWeight γ v h|) /
        faceSixthNorm (hiddenWeight β w) := by
  refine (starRatio_compare hp hb hn hp' hb' hn' x U).trans ?_
  unfold unitFace
  refine (mul_le_mul_of_nonneg_left (faceSixthNorm_normalize hp hb hp' hb')
    (by norm_num : (0 : ℝ) ≤ 6)).trans_eq ?_
  ring

end
end Paper.Occupied
