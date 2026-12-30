import SeaRatio.Factor

/-! The order of the root in the squared determinant counts a full repeated height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open Polynomial
variable {ι : Type*} [Fintype ι] (d : ι → ℝ)
omit [Fintype ι] in
theorem order_prod (z : ℂ) (s : Finset ι) :
    rootMultiplicity z (∏ j ∈ s, parcel (d j)) =
      ∑ j ∈ s, rootMultiplicity z (parcel (d j)) := by
  induction s using Finset.induction_on with
  | empty => simp [rootMultiplicity_eq_zero (show ¬ (1 : ℂ[X]).IsRoot z by simp)]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,rootMultiplicity_mul,ih]
    exact mul_ne_zero (parcel_ne _) (Finset.prod_ne_zero_iff.mpr fun _ _ => parcel_ne _)

theorem order_power (z : ℂ) (p : ℂ[X]) (h : p ≠ 0) (k : ℕ) :
    rootMultiplicity z (p ^ k) = k * rootMultiplicity z p := by
  induction k with
  | zero => simp [rootMultiplicity_eq_zero (show ¬ (1 : ℂ[X]).IsRoot z by simp)]
  | succ k ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h) h),ih,Nat.succ_mul]

def band (t : ℝ) := Finset.univ.filter fun i => d i = t

theorem band_order {t : ℝ} (ht : 0 < t) (hu : t < 1) :
    ∃ z : ℂ, rootMultiplicity z (∏ j, parcel (d j)) = (band d t).card := by
  obtain ⟨z,hz,hs⟩ := distinct_parcel ht hu
  refine ⟨z,?_⟩
  rw [order_prod]
  have he (j : ι) :
      rootMultiplicity z (parcel (d j)) = if d j = t then 1 else 0 := by
    by_cases hj : d j = t
    · rw [if_pos hj,hj,hs]
    · rw [if_neg hj]
      exact rootMultiplicity_eq_zero (fun h => hj ((isolated hz).mp h))
  simp_rw [he]
  simp [band,← Finset.sum_filter]

theorem band_four {p : ℂ[X]} (eq : p^4 = ∏ j, parcel (d j))
    {t : ℝ} (ht : 0 < t) (hu : t < 1) : 4 ∣ (band d t).card := by
  have hn : p ≠ 0 := by
    intro h
    exact (Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
      parcel_ne (d i))) (eq.symm.trans (by simp [h]))
  obtain ⟨z,hz⟩ := band_order d ht hu
  rw [← hz,← eq,order_power z p hn]
  exact dvd_mul_right _ _

#print axioms XuGap.SeaRatio.order_prod
#print axioms XuGap.SeaRatio.order_power
#print axioms XuGap.SeaRatio.band
#print axioms XuGap.SeaRatio.band_order
#print axioms XuGap.SeaRatio.band_four

end XuGap.SeaRatio
