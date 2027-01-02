import Su2Schur.Coefficients

/-! Sum all source subsets with arbitrary nonnegative weights and an independent order on each subset. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable {I : Type} [Fintype I] {h : ℝ} (hh : 0 < h) {A : Op l} [NeZero l]
    (ha : Aᵀ = -A) (hu : IsUnit A) (M : Matrix (Slot l) (Slot n) ℂ)
    (f : I → Test (Slot l)) {u : I → ℝ} (hp : ∀ i, 0 ≤ u i)

omit [NeZero l] [Fintype I] in
theorem selected_product (s : Finset I) (o : Fin s.card ≃ ↥s) :
    (∏ j, len (f (o j))) = ∏ i ∈ s, len (f i) := by
  rw [← Finset.prod_coe_sort s (fun i => len (f i))]
  exact o.prod_comp (fun i => len (f i.val))

include hp hu in
theorem every_subset (o : ∀ s : Finset I, Fin s.card ≃ ↥s) :
    (∑ s ∈ Finset.univ.powerset, (∏ i ∈ s, u i) *
       exterior (spinSize (Slot n) hh)
         (source (inverse_skew ha) M (blade (fun j => f (o s j))))) ≤
    Real.exp ((Real.sqrt ‖A⁻¹‖ + h * ‖M‖) * ∑ i, u i * len (f i)) := by
  let b := Real.sqrt ‖A⁻¹‖ + h * ‖M‖
  have hb : 0 ≤ b := by unfold b; positivity
  let v := fun i => b * (u i * len (f i))
  calc
    _ ≤ ∑ s ∈ Finset.univ.powerset, ∏ i ∈ s, v i := by
      apply Finset.sum_le_sum
      intro s _
      have ht := coefficient_bound ha hu M hh (fun j => f (o s j))
      rw [selected_product f s (o s)] at ht
      apply (mul_le_mul_of_nonneg_left ht (Finset.prod_nonneg (fun i _ => hp i))).trans_eq
      simp only [v,Finset.prod_mul_distrib,Finset.prod_const,b]
      ring
    _ = ∏ i, (1 + v i) := (Finset.prod_one_add _).symm
    _ ≤ ∏ i, Real.exp (v i) := by
      refine Finset.prod_le_prod (fun i _ => add_nonneg zero_le_one
        (mul_nonneg hb (mul_nonneg (hp i) (len_nonneg _)))) ?_
      intro i _
      exact (add_comm _ _).le.trans (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_sum,Finset.mul_sum]

end XuGap.Su2Construction.Schur
end
