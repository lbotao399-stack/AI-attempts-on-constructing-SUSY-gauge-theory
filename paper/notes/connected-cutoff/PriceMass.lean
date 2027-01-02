import PriceSheet

/-! # Per-site exponential support cost of the full signed family -/
set_option maxHeartbeats 750000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start YM.WilsonStartup.Padded
open scoped Classical
noncomputable section
variable {G : Gauge} {n : Side} {f : ℝ → ℝ} {c C : ℝ} {a : BudgetPoint}

theorem priceSheet_sum (a : BudgetPoint) (o : Site n) (hC : 0 ≤ C) :
    (∑ i : Sheet n, if (eInfo i).site = o then
      a.mass (eInfo i).support (i.elim (fun _ => ‖-share‖ * C) (fun _ => 0)) else 0) ≤
      Fintype.card PlaqAxes * (overhead a * C) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,BudgetPoint.mass,mul_zero,ite_self,
    Finset.sum_const_zero,add_zero,norm_neg,Real.norm_of_nonneg share_pos.le]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (fun _ : WilsonStartup.Cell n => _)]
  have h : (Fintype.card PlaqAxes:ℝ) * (overhead a * C) =
      ∑ _ : Signed, ∑ x : Site n, ∑ _ : PlaqAxes,
        if x = o then overhead a * (share * C) else 0 := by
    calc
      _ = share * ∑ _ : Signed, (Fintype.card PlaqAxes : ℝ) * (overhead a * C) := (fair _).symm
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp; ring
  rw [h]
  gcongr ∑ _, ∑ _, ∑ _, ?_ with s _ x _ i _
  change (if x = o then _ else _) ≤ _
  split
  · have hs := share_pos
    have hx := a.exponent_pos
    have he : (coverNumber a.B (Key.skin (s,x,i)) : ℝ) ≤ 5^4 := by
      exact_mod_cast skin_cost (b:=a) (s,x,i)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hx.le))
      (mul_nonneg hs.le hC)
  exact le_rfl

theorem priceSheet_budget (n : Side) (hC : 0 ≤ C)
    (hf : ∀ (p : WilsonStartup.Cell n) (o : Site n), o ∈ touched p →
      a.supBounds o (touched p) (priceCorrection G f c p) C) :
    (priceSheet G n f c).EBound a (Fintype.card PlaqAxes * (overhead a * C)) := by
  let E := fun i : Sheet n => i.elim (fun _ => ‖-share‖ * C) (fun _ => (0:ℝ))
  let T := fun i : ℕ => if fixed (Sheet n) i then E (name (Sheet n) i) else 0
  have he : ∀ i, a.supBounds ((priceSheet G n f c).reg i).site
      ((priceSheet G n f c).reg i).support ((priceSheet G n f c).E i) (T i) := by
    intro i
    simp only [T,priceSheet]; split
    · cases h : name (Sheet n) i with
      | inl p =>
        have hmem : p.native ∈ touched p.positive := p.skin_positive ▸ p.native_mem
        change a.supBounds p.native p.skin ((-share) • priceCorrection G f c p.positive) (‖-share‖ * C)
        rw [Key.skin_positive]
        exact times_bound _ (hf p.positive p.native hmem)
      | inr s => exact zero_bound
    exact zero_bound
  refine ⟨T,he,fun x => Padded.budget (α:=Sheet n) ?_ (fun i => ?_) (priceSheet_sum a x hC)⟩
  · intro i
    change (if _ then a.mass _ (ite ..) else _) = _
    by_cases h : fixed (Sheet n) i
    · rw [if_pos h,if_pos h]; rfl
    rw [if_neg h,if_neg h]; simp [BudgetPoint.mass]
  split
  · apply mul_nonneg (Real.exp_pos _).le
    simpa only [T,E,name_index,fixed_index,if_true] using (show 0 ≤ T (index i) from (he _).1)
  exact le_rfl

end
end Paper.Occupied
