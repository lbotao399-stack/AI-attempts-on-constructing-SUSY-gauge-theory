import XuGap.WardResolventPartition

/-!
# Composing bounds down an arbitrary finite Borel tree

The same exponential observable is integrated on every cell.
The child's change of center is exactly the branch response.
There is no independence requirement.
-/

noncomputable section
open MeasureTheory Set Function
open scoped BigOperators
namespace XuGap.WardResolvent

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (X : Ω → ℝ) (k : ℝ)

def price (s : Set Ω) (v : ℝ) : Prop :=
  (∫ x in s, Real.exp (-(k * X x)) ∂μ) ≤
    μ.real s * Real.exp (v - k * average μ X s)

variable [IsFiniteMeasure μ] {s : Set Ω} {v : ℝ}

theorem price_of_floor (hs : MeasurableSet s) (hi : Integrable (fun x => Real.exp (-(k*X x))) μ)
    (h : ∀ x ∈ s, k * (average μ X s - X x) ≤ v) :
    price μ X k s v := by
  unfold price
  rw [← smul_eq_mul, ← setIntegral_const]
  apply integral_mono_ae hi.integrableOn (integrable_const _)
  filter_upwards [ae_restrict_mem hs] with x hx
  exact Real.exp_le_exp.mpr (by linarith [h x hx])

theorem price_null (h : μ.real s = 0) : price μ X k s v := by
  have hz : μ s = 0 := (measureReal_eq_zero_iff (by finiteness)).mp h
  rw [price,h,zero_mul,Measure.restrict_eq_zero.mpr hz,integral_zero_measure]

omit [IsFiniteMeasure μ] in
theorem price_glue (hi : Integrable (fun x => Real.exp (-(k*X x))) μ)
    (r : J → Set Ω) (hr : ∀ i, MeasurableSet (r i))
    (hd : Pairwise (Disjoint on r)) (hu : ⋃ i, r i = s) (w : J → ℝ)
    (hw : ∀ i, price μ X k (r i) (w i))
    (h : (∑ i, μ.real (r i) * Real.exp (w i - step μ X k s (r i))) ≤
      μ.real s * Real.exp v) : price μ X k s v := by
  have hs : (∫ x in s, Real.exp (-(k*X x)) ∂μ) =
      ∑ i, ∫ x in r i, Real.exp (-(k*X x)) ∂μ := by
    rw [← hu]
    exact integral_fintype_iUnion hr hd fun _ => hi.integrableOn
  unfold price
  rw [hs]
  apply (Finset.sum_le_sum (fun i _ => hw i)).trans
  have he := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(k*average μ X s))).le
  rw [Finset.sum_mul,mul_assoc (μ.real s),← Real.exp_add,← sub_eq_add_neg] at he
  refine le_trans ?_ he
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← Real.exp_add,step]
  congr 2
  ring

#print axioms XuGap.WardResolvent.price
#print axioms XuGap.WardResolvent.price_of_floor
#print axioms XuGap.WardResolvent.price_null
#print axioms XuGap.WardResolvent.price_glue

end XuGap.WardResolvent
