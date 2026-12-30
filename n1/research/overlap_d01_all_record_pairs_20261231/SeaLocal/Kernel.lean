import SeaMoment.Result

/-! True zero height has even multiplicity. Its mass polynomial has a double root. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
open SeaRatio
open SeaMoment
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}

open Polynomial

theorem order_zero (t : ℝ) :
    rootMultiplicity 0 (parcel t) = if t = 0 then 2 else 0 := by
  by_cases h : t = 0
  · subst t
    simpa [parcel] using rootMultiplicity_X_sub_C_pow (0:ℂ) 2
  rw [if_neg h]
  apply rootMultiplicity_eq_zero
  simpa [IsRoot.def,parcel_eval] using h

theorem native_even (adm : gaugeDensity β U ≠ 0) : 2 ∣ copies U 0 := by
  obtain ⟨p,_,eq⟩ := native_fourth U adm
  have hn : p ≠ 0 := by
    intro h
    exact (Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ (Finset.univ : Finset (Slot n))) =>
      parcel_ne (energyEigen U i))) (eq.symm.trans (by simp [h]))
  have v := congrArg (rootMultiplicity (0:ℂ)) eq
  rw [order_power 0 p hn,order_prod] at v
  simp_rw [order_zero] at v
  simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at v
  unfold copies
  rw [zero_pow (by decide : 2 ≠ 0)]
  omega

theorem low_copies (adm : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (cu : c < 1) :
    2 ≤ copies U c := by
  have positive : 0 < copies U c := by
    obtain ⟨j,hj⟩ := located U hc
    exact Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  rcases (height_nonneg hc).eq_or_lt with e|e
  · subst c
    exact Nat.le_of_dvd positive (native_even adm)
  have l := Nat.le_of_dvd positive (interior_copies adm e cu)
  omega

#print axioms XuGap.SeaLocal.order_zero
#print axioms XuGap.SeaLocal.native_even
#print axioms XuGap.SeaLocal.low_copies

end XuGap.SeaLocal
