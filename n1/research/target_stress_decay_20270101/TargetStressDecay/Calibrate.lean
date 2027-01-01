import TargetStressDecay.Finite

/-! The constants are fixed before testing E. One small value is required at E and no condition below it. The remaining finitely many readings bound the higher dyadic windows. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def Calibrated (D : ℝ → ℝ) (A u v e W : ℝ) (m : ℕ) : Prop :=
  ∃ C E, 0 < E ∧ E ≤ e ∧ E ≤ 1 ∧ Panel D W C E m ∧
    scaled (Read D) 5 E ≤ 1 / (threshold A (atCost u v C m))^125

theorem calibrated_of_limit {D : ℝ → ℝ} {A u v W e : ℝ} {m : ℕ}
    (p : 0 < e) (d : 5 ≤ m) (l : Long D 5)
    (lim : Tendsto (fun r => D r * r^5) atTop (𝓝 0)) :
    Calibrated D A u v e W m := by
  obtain ⟨K,_,g⟩ := l
  let C := max 1 (max (Real.exp 2 * K) (W * 2^m))
  have c : 1 ≤ C := le_max_left _ _
  have a : Real.exp 2 * K ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have b : W * 2^m ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have t : Tendsto (scaled (Read D) 5) (𝓝[>] 0) (𝓝 0) := by
    have h := (lim.comp tendsto_inv_nhdsGT_zero).const_mul (Real.exp 2)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with E q
    simp [scaled,Read,div_eq_mul_inv,mul_assoc]
  have z : 0 < threshold A (atCost u v C m) := by
    exact lt_of_lt_of_le (by norm_num) (threshold_two _ _)
  obtain ⟨E,r,h,j⟩ := seed_of_limit (lt_min p zero_lt_one) t
    (1 / (threshold A (atCost u v C m))^125) (by positivity)
  exact ⟨C,E,r,le_trans h (min_le_left _ _),le_trans h (min_le_right _ _),
    panel_of_long g a r (le_trans h (min_le_right _ _)) d c b,j⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H
variable {η : Type*} [Fintype η] [Nonempty η]

theorem limit_of_calibrated {B D : ℝ → ℝ} {P : ℝ → Op} {G : η → ℝ → Op}
    {A u v W e : ℝ} {m N : ℕ}
    (cuts : Cuts P) (p : ∀ x, 0 < x → 0 ≤ B x)
    (mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y)
    (d : 5 ≤ m) (w : 0 ≤ W) (grow : ∀ x, 0 < x → B x ≤ W * (1+x)^m)
    (read : ∀ x, 0 < x → B x ≤ Read D x)
    (a : 0 ≤ A) (l : 0 ≤ u) (r : 0 ≤ v)
    (lo : Low B (height G) A e) (ord : 24 < N) (summ : 2*m < N)
    (loc : ∀ E, 0 < E → E ≤ e → ∀ L, 4 ≤ L →
      ∀ i, LocalAction P B (G i (E/2)) u v E L N)
    (h : Calibrated D A u v e W m) :
    Tendsto (scaled B 5) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,E,y,g,s,b,t⟩ := h
  exact single a (atCost_nonneg l) b.1 d p lo
    (fun x q k j => at_energy cuts p l r q j summ ord (loc x q k))
    y g (above_of_panel y s d w grow read b)
    ((div_le_div_of_nonneg_right (read _ y) (by positivity : 0 ≤ E^5)).trans t) mono

end
end TargetStressDecay

#print axioms TargetStressDecay.Calibrated
#print axioms TargetStressDecay.calibrated_of_limit
#print axioms TargetStressDecay.limit_of_calibrated
