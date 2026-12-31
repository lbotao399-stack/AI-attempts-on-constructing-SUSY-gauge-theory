import WardDag.Terms

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! Power bounds that are uniform over orthonormal pairs of directions. Used by N11, N12. -/

namespace GoT.PowerBound

open Theory

def Sm (f : ℝ → E4 → E4 → ℂ) : Prop :=
  ∃ C δ r : ℝ, 0 < δ ∧ 0 < r ∧ ∀ s, 0 < s → s ≤ r → ∀ w η : E4, ‖w‖ = 1 → ‖η‖ = 1 → ⟪w, η⟫_ℝ = 0 →
    ‖f s w η‖ ≤ C * s ^ δ

theorem Sm.add {f g} (hf : Sm f) (hg : Sm g) : Sm fun s w η => f s w η + g s w η := by
  obtain ⟨C, δ, r, hδ, hr, h⟩ := hf
  obtain ⟨C', δ', r', hδ', hr', h'⟩ := hg
  refine ⟨|C| + |C'|, min δ δ', min 1 (min r r'), lt_min hδ hδ', lt_min one_pos (lt_min hr hr'), ?_⟩
  intro s s0 hs w η hw hη ho
  have h1 : s ≤ 1 := hs.trans (min_le_left _ _)
  have h2 := h s s0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) w η hw hη ho
  have h3 := h' s s0 (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) w η hw hη ho
  have p1 : s ^ δ ≤ s ^ min δ δ' := Real.rpow_le_rpow_of_exponent_ge s0 h1 (min_le_left _ _)
  have p2 : s ^ δ' ≤ s ^ min δ δ' := Real.rpow_le_rpow_of_exponent_ge s0 h1 (min_le_right _ _)
  have q1 : C * s ^ δ ≤ |C| * s ^ min δ δ' :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg s0.le _)).trans
      (mul_le_mul_of_nonneg_left p1 (abs_nonneg _))
  have q2 : C' * s ^ δ' ≤ |C'| * s ^ min δ δ' :=
    (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.rpow_nonneg s0.le _)).trans
      (mul_le_mul_of_nonneg_left p2 (abs_nonneg _))
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h2.trans q1) (h3.trans q2))

theorem Sm.zero : Sm fun _ _ _ => 0 :=
  ⟨0, 1, 1, one_pos, one_pos, fun s _ _ _ _ _ _ _ => by simp⟩

theorem Sm.sum {ι} (t : Finset ι) {f : ι → ℝ → E4 → E4 → ℂ} (h : ∀ i, Sm (f i)) :
    Sm fun s w η => ∑ i ∈ t, f i s w η := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Sm.zero
  | insert i t hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- the factor `s η_ν / 2` -/
theorem Sm.coef {f} (hf : Sm f) (ν : Fin 4) : Sm fun s w η => ((s / 2 * η ν : ℝ) : ℂ) * f s w η := by
  obtain ⟨C, δ, r, hδ, hr, h⟩ := hf
  refine ⟨|C|, δ, min 1 r, hδ, lt_min one_pos hr, fun s s0 hs w η hw hη ho => ?_⟩
  have h2 := h s s0 (hs.trans (min_le_right _ _)) w η hw hη ho
  have h1 : s ≤ 1 := hs.trans (min_le_left _ _)
  have e : ‖η ν‖ ≤ 1 := (PiLp.norm_apply_le η ν).trans hη.le
  have b : ‖((s / 2 * η ν : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg (η ν)]
  rw [norm_mul]
  calc _ ≤ 1 * ‖f s w η‖ := mul_le_mul_of_nonneg_right b (norm_nonneg _)
    _ ≤ C * s ^ δ := by rw [one_mul]; exact h2
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg s0.le _)

theorem Sm.neg {f} (hf : Sm f) : Sm fun s w η => -f s w η := by
  simpa only [Sm, norm_neg] using hf

theorem small {T : Theory} {z Z} (h : T.Small z Z) (P : T.Probe) :
    Sm fun s w _ => P.on (z s w) (Z s w) := by
  obtain ⟨C, δ, r, hδ, hr, h⟩ := h P
  exact ⟨C, δ, r, hδ, hr, fun s s0 hs w _ hw _ _ => h s s0 hs w hw⟩

end GoT.PowerBound
