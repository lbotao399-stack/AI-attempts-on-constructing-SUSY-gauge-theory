import LatticeLinks.Tower
import IndexFour.Main

/-! Divisibility by four at each point in the original plaquette support. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
open scoped Kronecker
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1AdjointAlgebraU01
open SplitIndex
namespace LatticeLinks

theorem face_as_loop {n : ℕ} [NeZero n] (U : Config n)
    (x : Site n) (i j : Fin 4) :
    flat (box n) U x i j = ‖(1:Mat2)-plaquette U x i j‖ := by
  let a := U (x,i)*U (advance x i,j)
  let b := U (x,j)*U (advance x j,i)
  have hp : plaquetteGroup U x i j = a*b⁻¹ := by simp [plaquetteGroup,a,b,mul_assoc]
  change gap a b = _
  rw [← keep_right a b b⁻¹,mul_inv_cancel,← hp,AffineLinks.gap,fund_one,
    plaquette_group_matrix,norm_sub_rev]

theorem support_defect {n : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (h : gaugeDensity β U ≠ 0) : Defect (box n) U (1/120) := by
  rw [defect_iff]
  intro x i j
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [face_as_loop]
    exact (actual_plaquette_admitted β U h x i j lt).le
  · subst j
    rw [flat_diag]
    norm_num
  · rw [flat_swap,face_as_loop]
    exact (actual_plaquette_admitted β U h x j i gt).le

open XuGap (ActualU1FiniteRegulator)
open XuGap.OriginalMeasure

def physical_tower (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) : IndexFour.Tower (box r.geometry.n) U :=
  tower _ _ (support_defect r.beta U h)

theorem four (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) : (4:ℤ) ∣ indexValue r U :=
  IndexFour.four_dvd_index_of_refined r U h (physical_tower r U h)

end LatticeLinks

#print axioms LatticeLinks.face_as_loop
#print axioms LatticeLinks.support_defect
#print axioms LatticeLinks.four
