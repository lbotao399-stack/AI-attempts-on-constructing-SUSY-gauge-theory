import SeaFour.Debit
import SeaFour.Atom

/-! An exact kernel count for survival of the common real prefactor. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
include a hc hd in
theorem zero_balance (ok : Available U c d) :
    ((remainderSet U c d).filter fun i => energyEigen U i = 0).card +
      (debit c + debit d) = copies U 0 := by
  have w : Withdraw U c d (held U c d) := by
    have h := withdrawable a hc hd ok
    rw [held,dif_pos h]
    exact h.choose_spec
  rw [← exact_debit w, copies,zero_pow (by decide : 2 ≠ 0)]
  have s := Finset.sum_sdiff (f:=fun i => if energyEigen U i = 0 then (1:ℕ) else 0)
    (Finset.subset_univ (held U c d))
  simpa only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,remainderSet] using s

include a hc hd in
theorem survives (ok : Available U c d) :
    0 < reserve U c d 0 ↔ copies U 0 = debit c + debit d := by
  have b := zero_balance a hc hd ok
  have l (i) : level (energyEigen U i) 0 = energyEigen U i := by simp [level]
  constructor
  · intro h
    have z : ((remainderSet U c d).filter fun i => energyEigen U i = 0) = ∅ := by
      ext i
      simp only [Finset.not_mem_empty,iff_false]
      intro e
      obtain ⟨m,p⟩ := Finset.mem_filter.mp e
      have u := pow_pos h 4
      rw [reserve_pow a, Finset.prod_eq_zero m ((l i).trans p)] at u
      exact (lt_irrefl (0:ℝ)) u
    rw [z,Finset.card_empty,zero_add] at b
    exact b.symm
  · intro h
    have z : ((remainderSet U c d).filter fun i => energyEigen U i = 0) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    apply Real.sqrt_pos.mpr
    apply Real.sqrt_pos.mpr
    apply Finset.prod_pos
    intro i m
    rw [l]
    exact lt_of_le_of_ne (energy_range U a i).1 fun p =>
      (Finset.not_mem_empty i) (z ▸ (Finset.mem_filter.mpr ⟨m,p.symm⟩ :
        i ∈ (remainderSet U c d).filter fun j => energyEigen U j = 0))

#print axioms XuGap.SeaFour.zero_balance
#print axioms XuGap.SeaFour.survives

end XuGap.SeaFour
