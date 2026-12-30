import WilsonPatch.SingleLink

/-!
# Products of continuous tests with triangular dependence on Haar variables
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {I : Type} [Fintype I] [DecidableEq I]
variable (r : I → ℕ) (T : Finset I) (f : I → Board I → ℝ) (m : I → ℝ)
variable (c : ∀ i, Continuous (f i))
variable (step : ∀ i ∈ T, ∀ A : Board I, (∫ u, f i (oneEdge i u*A) ∂gaugeHaar) = m i)
variable (other : ∀ i ∈ T, ∀ j ∈ T, j ≠ i → r j ≤ r i →
  ∀ u A, f j (oneEdge i u*A) = f j A)

include c step other

theorem triangular_step {s : Finset I} (q : s ⊆ T) {i : I} (a : i ∈ s)
    (v : ∀ j ∈ s, r j ≤ r i) :
    (∫ A, (∏ j ∈ s, f j A) ∂haarGrid I) =
      m i * ∫ A, (∏ j ∈ s.erase i, f j A) ∂haarGrid I := by
  have z : Continuous (fun A => ∏ j ∈ s, f j A) :=
    continuous_finset_prod _ fun j _ => c j
  rw [average_edge i z,←integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun A => ?_)
  have t (u : SU2) :
      (∏ j ∈ s, f j (oneEdge i u*A)) =
        f i (oneEdge i u*A) * ∏ j ∈ s.erase i, f j A := by
    rw [←mul_prod_erase s _ a]
    congr 1
    apply prod_congr rfl
    intro j h
    obtain ⟨x,y⟩ := mem_erase.mp h
    exact other i (q a) j (q y) x (v j y) u A
  simp_rw [t]
  rw [integral_mul_const,step i (q a)]

theorem triangular_mean (s : Finset I) (q : s ⊆ T) :
    (∫ A, (∏ j ∈ s, f j A) ∂haarGrid I) = ∏ j ∈ s, m j := by
  induction s using Finset.strongInductionOn
  next s ih =>
    rcases s.eq_empty_or_nonempty with e | a
    · simp [e]
    obtain ⟨p,h,v⟩ := s.exists_max_image r a
    rw [triangular_step r T f m c step other q h v,
      ih _ (erase_ssubset h) ((erase_subset p s).trans q)]
    exact mul_prod_erase s m h

#print axioms XuGap.MagneticGrid.WilsonPatch.triangular_step
#print axioms XuGap.MagneticGrid.WilsonPatch.triangular_mean

end XuGap.MagneticGrid.WilsonPatch
