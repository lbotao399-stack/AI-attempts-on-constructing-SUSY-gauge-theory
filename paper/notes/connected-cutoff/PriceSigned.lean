import PriceMass
import PriceOrbit

/-! # Covariance, validity and value of the signed regular family -/
set_option maxHeartbeats 650000
namespace Paper.Occupied
open YM YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start YM.WilsonStartup.Padded
open scoped Classical ContDiff
noncomputable section
variable {G : Gauge} {n : Side} {f : ℝ → ℝ} {c C : ℝ} {a : BudgetPoint}

theorem priceEntry_oriented (f : ℝ → ℝ) (c : ℝ) (s : Signed) (x : Site n)
    (i : Sheet n) (U : Config G n) :
    priceEntry G f c (sheetAction s x i) U = priceEntry G f c i (pull s x U) := by
  cases i with
  | inl i =>
    exact congrArg ((-share) * ·) (priceCorrection_oriented f c s x i U)
  | inr i => rfl

theorem priceSheet_moves (G : Gauge) (f : ℝ → ℝ) (c : ℝ) (s : Signed) (x : Site n) :
    Nonempty ((priceSheet G n f c).Moves s x) := by
  refine ⟨{ ep := sends (sheetAction s x), kp := sends (footAction s x),
            reg_site := fun i => ?_, reg_support := fun i => ?_, forced_support := fun i => ?_,
            forced_inventory := fun i => ?_, forced_tests := fun _ _ => Iff.rfl,
            valuesE := fun i U => ?_, valuesK := fun _ _ => rfl }⟩
  · change (eInfo _).site = affine s x (eInfo _).site
    rw [name_sends,eInfo_transport]
  · change (eInfo _).support = Finset.image _ (eInfo _).support
    rw [name_sends,eInfo_transport]
  · change (name (Foot n) _).val.1 = (name (Foot n) i).val.1.image _
    rw [name_sends,foot_trans]
  · change (name (Foot n) _).val.2 = (name (Foot n) i).val.2.image _
    rw [name_sends,foot_trans]
  simp only [priceSheet,name_sends,fixed_sends]
  split
  · exact priceEntry_oriented ..
  rfl

theorem priceSheet_valid (n : Side) (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : _root_.deriv f 0 = 0) (hC : 0 ≤ C)
    (h : ∀ (p : WilsonStartup.Cell n) (o : Site n), o ∈ touched p →
      a.supBounds o (touched p) (priceCorrection G f c p) C) :
    (priceSheet G n f c).Valid a (Fintype.card PlaqAxes * (overhead a * C)) 0 :=
  ⟨priceSheet_regular G n hf hf0 hf1 _ _,priceSheet_forced ..,priceSheet_moves G f c,
    priceSheet_budget n hC h,priceSheet_no_cost ..⟩

theorem priceSheet_additive (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) (U : Config G n) :
    (priceSheet G n f c).additive a U = -share * ∑ i : Key n,
      masked a.threshold i.skin (priceCorrection G f c i.positive) U := by
  unfold Activities.additive
  rw [totals (α:=Sheet n) (g:=fun i => masked a.threshold (eInfo i).support
    (priceEntry G f c i) U) (fun i => ?_), Fintype.sum_sum_type]; swap
  · unfold Activities.regularOccurrence
    simp only [priceSheet]
    split
    · rfl
    exact masked_zero ..
  have he (q : Blank n) : priceEntry G f c (Sum.inr q) = 0 := rfl
  simp_rw [he,masked_zero,Finset.sum_const_zero,add_zero,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change masked a.threshold i.skin ((-share) • priceCorrection G f c i.positive) U = _
  by_cases h : Healthy a.threshold i.skin U
  · rw [masked_eq _ _ _ _ h,masked_eq _ _ _ _ h]; rfl
  rw [masked_ne _ _ _ _ h,masked_ne _ _ _ _ h,mul_zero]

theorem priceSheet_unmasked (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) (U : Config G n)
    (h : flags a.threshold U = ∅) :
    (priceSheet G n f c).additive a U =
      -(∑ p : WilsonStartup.Cell n, priceCorrection G f c p U) := by
  rw [priceSheet_additive,neg_mul,← priceCorrection_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => masked_eq _ _ _ _ (by simp [Healthy,h])

theorem priceSheet_gas_off (f : ℝ → ℝ) (c : ℝ) (a : BudgetPoint) (U : Config G n)
    (h : flags a.threshold U ≠ ∅) : (priceSheet G n f c).gas a U = 0 := by
  unfold Activities.gas
  rw [← tsum_zero (α:=ℝ) (β:=Finset ℕ)]
  refine tsum_congr fun s => ?_
  unfold Activities.gasOccurrence
  split
  · next hs =>
      have hn : s ≠ ∅ := fun he => h (hs.2.symm.trans (by simp [he]))
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      exact Finset.prod_eq_zero hi rfl
  rfl

end
end Paper.Occupied
