import TargetThinGluino.Decay

/-! A physical coordinate with margins at zero and at a full period gives a lattice-distance bound, even on the even half-period seam. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

def gap (d δ : ℝ) (x y : Space) : Prop :=
  ∃ μ : Fin 4, δ ≤ |x μ - y μ| ∧ |x μ - y μ| ≤ d - δ

theorem periodic_gap {a d δ : ℝ} {s t : ℤ} (ha : 0 < a) (he : a * (N:ℝ) = d)
    (h : (N.val : ℤ) ∣ s - t)
    (h₁ : δ ≤ |a * (s:ℝ)|) (h₂ : |a * (s:ℝ)| ≤ d - δ) :
    δ ≤ a * t.natAbs := by
  have tn : (t.natAbs:ℝ) = |(t:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [tn, ← abs_of_pos ha, ← abs_mul]
  by_contra! hl
  have lt : a * |((s - t : ℤ) : ℝ)| < a * N := by
    rw [he, ← abs_of_pos ha, ← abs_mul, Int.cast_sub, mul_sub]
    exact (abs_sub _ _).trans_lt (by linarith only [h₂, hl])
  have r := (mul_lt_mul_iff_right₀ ha).mp lt
  have f : |s - t| < (N.val:ℤ) := by exact_mod_cast r
  have g : s = t := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd h f)
  exact (not_lt_of_ge h₁) (g.symm ▸ hl)

theorem physical_distance {d δ : ℝ} (hd : 0 < d) {x y : Lattice N}
    (h : gap d δ (position (d/N) x) (position (d/N) y)) :
    δ ≤ d / N * distance x y := by
  obtain ⟨μ, h₁, h₂⟩ := h
  let s := (x μ).valMinAbs - (y μ).valMinAbs
  let t := ((x - y) μ).valMinAbs
  have hm : (N.val:ℤ) ∣ s - t := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [s, t, Pi.sub_apply]
  have ha : 0 < d / N := by positivity
  have he : position (d/N) x μ - position (d/N) y μ = d / N * (s:ℝ) := by
    simp [s, position, mul_sub]
  rw [he] at h₁ h₂
  have b : t.natAbs ≤ distance x y := Finset.le_sup
    (f := fun ν => ((x-y) ν).valMinAbs.natAbs) (Finset.mem_univ μ)
  exact (periodic_gap ha (div_mul_cancel₀ _ (by positivity)) hm h₁ h₂).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast b) ha.le)

end
end TargetThinGluino

#print axioms TargetThinGluino.gap
#print axioms TargetThinGluino.periodic_gap
#print axioms TargetThinGluino.physical_distance
