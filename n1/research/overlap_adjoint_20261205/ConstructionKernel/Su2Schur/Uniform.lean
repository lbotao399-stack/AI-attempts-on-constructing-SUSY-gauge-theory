import Su2Schur.Output
import Su2Joint.SourceOrder

/-! Ordered coefficients and the sum over all subsets, including the extensive norm of the retained coarse density. -/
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

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero n] {β m h : ℝ} {U : Config (n*3)} {k : ℕ} {I : Type}

theorem intrinsic (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hh : 0 < h) :
    Real.sqrt ‖(augmented (majoranaMatrix U m) (mean U))⁻¹‖ +
      h * ‖response (majoranaMatrix U m) (mean U)‖ ≤
      100 + h * (Real.sqrt 3 * 10000) := by
  refine add_le_add ((Real.sqrt_le_sqrt (physical_unit hg hm).2).trans ?_)
    (mul_le_mul_of_nonneg_left (response_bound hg hm) hh.le)
  exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)

theorem word_bound (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hh : 0 < h) (f : Fin k → Test (Slot (n*3))) :
    exterior (spinSize (Slot n) hh) (monomials hg m (blade f)) ≤
      (100 + h * (Real.sqrt 3 * 10000))^k * ∏ i, len (f i) := by
  apply (coefficient_bound (augmented_skew _ (mean U) (physical_skew_closed hg m))
    (physical_unit hg hm).1 (response (majoranaMatrix U m) (mean U)) hh f).trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (intrinsic hg hm hh) _)
    (Finset.prod_nonneg fun _ _ => len_nonneg _)

theorem left_tags [DecidableEq I] (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ)
    (f : I → Test (Slot (n*3))) (L : List I) (hl : L.Nodup) (q : Fin k → I)
    (hq : ∀ j, q j ∈ L) (p : Bra (Slot (n*3))) :
    imagePolynomial hg m (Joint.coefficient (Slot (n*3)) (List.ofFn q) (supplied f L p)) =
      ((-1:ℂ)^(k*(k-1)/2)) • imagePolynomial hg m (blade (f ∘ q) * p) := by
  rw [supplied_order f L hl q hq,imagePolynomial,map_smul,smul_mul_assoc]
  rfl

theorem all_coefficients [Fintype I] (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    (hh : 0 < h) (f : I → Test (Slot (n*3))) (u : I → ℝ) (hp : ∀ i, 0 ≤ u i)
    (o : ∀ s : Finset I, Fin s.card ≃ ↥s) :
    (∑ s ∈ Finset.univ.powerset, (∏ i ∈ s, u i) *
       exterior (spinSize (Slot n) hh)
         (imagePolynomial hg m (blade (fun j => f (o s j))))) ≤
    Real.exp ((100 + h * (Real.sqrt 3 * 10000)) * (∑ i, u i * len (f i)) +
      6 * (n:ℝ)^4 * h^2 * 30003) := by
  let W := Joint.weight (reduced (majoranaMatrix U m) (mean U))
  let s := spinSize (Slot n) hh
  calc
    _ ≤ (∑ t ∈ Finset.univ.powerset, (∏ i ∈ t, u i) *
          exterior s (monomials hg m (blade (fun j => f (o t j))))) * exterior s W := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (exterior_mul _ _ _)
        (Finset.prod_nonneg (fun i _ => hp i))
    _ ≤ _ := by
      rw [Real.exp_add]
      refine mul_le_mul ?_ ?_ (nonnegative _ _) (Real.exp_pos _).le
      · apply (every_subset hh (augmented_skew _ _ (physical_skew_closed hg m))
          (physical_unit hg hm).1 (response (majoranaMatrix U m) (mean U)) f hp o).trans
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (intrinsic hg hm hh)
          (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (len_nonneg _)))
      exact (density_bound _ hh).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (reduced_bound hg hm) (by positivity)))

theorem nullity (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    Module.finrank ℂ (LinearMap.ker (majoranaMatrix U m).mulVecLin) =
    Module.finrank ℂ (LinearMap.ker (reduced (majoranaMatrix U m) (mean U)).mulVecLin) :=
  kernel_equivalence _ _ (physical_unit hg hm).1

end XuGap.Su2Construction.Schur
end
