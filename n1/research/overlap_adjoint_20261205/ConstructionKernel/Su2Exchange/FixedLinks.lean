import Su2Exchange.Oscillation

/-! Exact diagonal formula and a quantitative bound at two arbitrary admitted fields. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

def atom (m : ℝ) (U : Config (n*3)) (i : Slot (n*3)) :=
  slotLog (Fine.lifted U m) i

def logCost (s m : ℝ) := 20000 * liftDifference (2*s) m

theorem logCost_pos (s m : ℝ) : 0 < logCost s m := by
  unfold logCost liftDifference massCost transportCost
  positivity

theorem physical_contraction (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1) : ‖residual (Fine.lifted U m)‖ ≤ contraction :=
  (lift_contraction h hm hm').trans (by norm_num [contraction])

theorem log_pf (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1) :
    ∑ i, atom m U i = Real.log (Scalar.pf (Fine.lifted U m)).re := by
  obtain ⟨hp,he,hd⟩ := Scalar.positive e h hm
  have ht := logarithm (physical_contraction h hm hm')
  rw [← hd,norm_pow,← he,Complex.norm_of_nonneg hp.le,Real.log_pow,Nat.cast_ofNat] at ht
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) ht

theorem local_log (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (h' : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : Room d 1) (i : Slot (n*3)) :
    |atom m U i - atom m W i| ≤ logCost d.rate m * ∑ e : Link (n*3),
      Real.exp (-(4*d.rate) * (Network.length i.1 e.1 : ℝ)) * ‖actual U e - actual W e‖ := by
  let f := fun x => -(2*d.rate) * (Network.length i.1 x:ℝ)
  have hf : Slope (2*d.rate) f := incline i.1 (by linarith [d.rate_pos])
  have he : slots f i = slots (-f) i := by simp [slots,f]
  have ht := hd.tilt.trans ((width_small zero_le_one).trans (by norm_num : (1:ℝ)/32768 ≤ 1/16384))
  apply (slot_oscillation i (slots f) (slots (-f)) he
    (tilted_contraction h hm hm' hm' hd hf)
    (tilted_contraction h' hm hm' hm' hd hf.neg)
    (physical_contraction h hm hm') (physical_contraction h' hm hm')).trans
  apply (mul_le_mul_of_nonneg_left (change_lift h h' m ht hf hf.neg) (by norm_num : (0:ℝ) ≤ 20000)).trans_eq
  rw [logCost,mul_assoc]
  unfold Quartic.change
  congr 2
  apply sum_congr rfl
  intro e _
  rw [Pi.neg_apply]
  dsimp [f]
  ring_nf

end XuGap.Su2Construction.Exchange
end

/-! A full Pfaffian comparison with a price per altered fine link, uniform through zero mass. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

theorem total_log (e : Even n)
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (h' : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1) (hd : Room d 1) :
    |Real.log (Scalar.pf (Fine.lifted U m)).re -
      Real.log (Scalar.pf (Fine.lifted W m)).re| ≤
      logCost d.rate m * slotCost (4*d.rate) *
        ∑ l, ‖actual U l - actual W l‖ := by
  rw [← log_pf e h hm hm',← log_pf e h' hm hm',← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => local_log h h' hm hm' hd i)).trans
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (logCost_pos _ _).le
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp_rw [Network.flip _ l.1]
  exact slots_sum _ (by linarith [d.rate_pos])

omit [NeZero n] in
theorem changed_links (K : Finset (Link (n*3))) (hk : ∀ l ∉ K, U l = W l) :
    (∑ l, ‖actual U l - actual W l‖) ≤ 2 * K.card := by
  rw [← sum_subset (subset_univ K) (f:=fun l => ‖actual U l - actual W l‖)
    (fun l _ hl => by simp [actual,hk l hl])]
  apply (sum_le_card_nsmul _ _ 2 ?_).trans_eq
  · rw [nsmul_eq_mul,mul_comm]
  intro l _
  exact (norm_sub_le _ _).trans (by rw [actual,actual,color_unit,color_unit]; norm_num)

def changeCost (s : ℝ) := 2 * logCost s 0 * slotCost (4*s)

theorem logCost_mono (s : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1) :
    logCost s m ≤ logCost s 0 := by
  unfold logCost liftDifference massCost
  rw [abs_of_nonneg (sub_nonneg.mpr hm'),sub_zero,abs_one]
  gcongr
  linarith

theorem surgery_pf (e : Even n)
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (h' : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hm' : m ≤ 1)
    (K : Finset (Link (n*3))) (hk : ∀ l ∉ K, U l = W l) :
    (Scalar.pf (Fine.lifted U m)).re ≤
      Real.exp (changeCost (window 1 zero_le_one).rate * K.card) *
        (Scalar.pf (Fine.lifted W m)).re := by
  let s := (window 1 zero_le_one).rate
  have hs : 0 < s := Window.rate_pos _
  have hd := room 1 zero_le_one
  have hx := (le_abs_self _).trans (total_log e h h' hm hm' hd)
  have hp := (cost_pos (show 0 < 4*s by positivity)).le
  have hh := hx.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (logCost_mono s hm hm') hp)
    (changed_links K hk) (sum_nonneg fun _ _ => norm_nonneg _)
    (mul_nonneg (logCost_pos _ _).le hp))
  have hb := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hh)
  rw [Real.exp_add,Real.exp_log (Scalar.positive e h hm).1,
    Real.exp_log (Scalar.positive e h' hm).1] at hb
  apply hb.trans_eq
  unfold changeCost s
  ring_nf

end XuGap.Su2Construction.Exchange
end

/-! On the exact based slice the solved links are the coarse links themselves. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {U W : Config (n*3)} {d : Window}

variable {V : Config n} {y z : Remaining n → SU2}
open scoped Classical

omit [NeZero n] in
theorem axis_stem (x : Site n) (μ : Fin 4) (i : Fin 3) :
    piece (x,μ) i = stem x 0 μ i := by
  fin_cases μ <;> rfl

omit [NeZero n] in
theorem slice_solved (V : Config n) (y : Remaining n → SU2) (e : Link n) :
    slice V y (solved e) = V e := by
  obtain ⟨x,μ⟩ := e
  have h₁ : Block.first (x,μ) = twig x 0 μ 0 (by decide) :=
    Subtype.ext (axis_stem x μ 0)
  have h₂ : Block.second (x,μ) = twig x 0 μ 1 (by decide) :=
    Subtype.ext (axis_stem x μ 1)
  rw [slice,solved,rebuild_solved,h₁,h₂,attach_unit _ (on_forest _ _ _ _ _),
    attach_unit _ (on_forest _ _ _ _ _)]
  simp

omit [NeZero n] in
theorem slice_entry (V : Config n) (y : Remaining n → SU2) (e : Remaining n) :
    slice V y e.val.val = y e := by
  rw [slice,rebuild_free,attach_free]

omit [NeZero n] in
theorem slice_variation (V : Config n) (y z : Remaining n → SU2) (a : Link (n*3) → ℝ) :
    (∑ l, a l * ‖actual (slice V y) l - actual (slice V z) l‖) =
      ∑ l, a l.val.val * ‖adMatrix (y l) - adMatrix (z l)‖ := by
  rw [← (linkOrder n).sum_comp,Fintype.sum_sum_type]
  simp only [free_order,solved_order,actual,slice_solved,sub_self,norm_zero,mul_zero,sum_const_zero,add_zero]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun e => e ∈ forest n)]
  refine Eq.trans (congrArg₂ (fun x y : ℝ => x + y) ?_ ?_) (zero_add _)
  · apply sum_eq_zero
    intro l _
    rw [slice,slice,rebuild_free,rebuild_free,attach_unit _ l.property,attach_unit _ l.property]
    simp
  refine sum_congr ?_ ?_
  · ext l
    simp
  intro l _
  rw [slice_entry,slice_entry]

theorem slice_local (h : gaugeDensity β (slice V y) ≠ 0)
    (h' : gaugeDensity β (slice V z) ≠ 0) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hd : Room d 1) (i : Slot (n*3)) :
    |atom m (slice V y) i - atom m (slice V z) i| ≤ logCost d.rate m *
      ∑ l : Remaining n, Real.exp (-(4*d.rate) * (Network.length i.1 l.val.val.1 : ℝ)) *
        ‖adMatrix (y l) - adMatrix (z l)‖ := by
  have hx := local_log (active h) (active h') hm hm' hd i
  rw [slice_variation _ _ _ (fun l => Real.exp (-(4*d.rate) * (Network.length i.1 l.1 : ℝ)))] at hx
  exact hx

end XuGap.Su2Construction.Exchange
end
