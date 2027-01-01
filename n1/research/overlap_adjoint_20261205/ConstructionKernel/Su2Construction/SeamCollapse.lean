import Su2Construction.Cochain

/-! A cellular contraction in one coordinate. Sum toward that coordinate's
next wrap. The signs are kept as the signed boundary of a square. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

variable {n : ℕ} [NeZero n]

theorem transverse_coordinate (x : Site n) (μ ν : Fin 4) (hne : μ ≠ ν) (k : ℕ) :
    coord (((advancePerm μ)^k) x) ν = coord x ν := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact (advance_coord_other _ μ ν hne).trans ih

def toSeam (x : Site n) (μ : Fin 4) : ℕ := n - (coord x μ).val

theorem toSeam_step (x : Site n) (μ : Fin 4) (h : (coord x μ).val + 1 < n) :
    toSeam x μ = toSeam (advance x μ) μ + 1 := by
  have e : (coord (advance x μ) μ).val = (coord x μ).val + 1 := by
    simpa only [pow_one,Nat.mod_eq_of_lt h] using coord_advancePow x μ 1
  rw [toSeam,toSeam,e]
  omega

theorem toSeam_other (x : Site n) (μ ν : Fin 4) (h : μ ≠ ν) :
    toSeam (advance x μ) ν = toSeam x ν := by
  simp only [toSeam,advance_coord_other x μ ν h]

variable (B : Site n → Fin 4 → Fin 4 → ZMod 2)

def pushToSeam (μ : Fin 4) : Link n → ZMod 2 :=
  fun l => ∑ i ∈ Finset.range (toSeam l.1 μ), B (((advancePerm μ)^i) l.1) μ l.2

theorem seam_step (x : Site n) (μ ν : Fin 4) (h : (coord x μ).val + 1 < n) :
    pushToSeam B μ (x,ν) = pushToSeam B μ (advance x μ,ν) + B x μ ν := by
  simp only [pushToSeam]
  rw [toSeam_step x μ h,Finset.sum_range_succ']
  simp only [pow_succ,Equiv.Perm.mul_apply,pow_zero,Equiv.Perm.one_apply]
  rfl

theorem seam_parallel (hb : closedBackground B) (x : Site n) (μ ν : Fin 4)
    (h : (coord x μ).val + 1 < n) :
    (B + coboundary (pushToSeam B μ)) x μ ν = 0 := by
  have hd (y : Site n) : pushToSeam B μ (y,μ) = 0 := by simp [pushToSeam,hb.1]
  simp only [Pi.add_apply,coboundary,hd,seam_step B x μ ν h]
  abel

theorem seam_transverse (hb : closedBackground B) (x : Site n) (μ ν ρ : Fin 4)
    (hν : ν ≠ μ) (hρ : ρ ≠ μ) :
    (B + coboundary (pushToSeam B μ)) x ν ρ =
      B (((advancePerm μ)^(toSeam x μ)) x) ν ρ := by
  have hd (z : Site n) : B (advance z μ) ν ρ - B z ν ρ =
      (B (advance z ν) μ ρ - B z μ ρ) - (B (advance z ρ) μ ν - B z μ ν) := by
    exact sub_eq_zero.mp (by convert hb.2.2 z μ ν ρ using 1; abel)
  have he := Finset.sum_range_sub
    (fun i => B (((advancePerm μ)^i) x) ν ρ) (toSeam x μ)
  have hs (i : ℕ) : ((advancePerm μ)^(i+1)) x = advance (((advancePerm μ)^i) x) μ := by
    rw [pow_succ',Equiv.Perm.mul_apply]
    rfl
  simp only [hs,hd,Finset.sum_sub_distrib,pow_zero,Equiv.Perm.one_apply] at he
  simp only [Pi.add_apply,coboundary,pushToSeam,toSeam_other x ν μ hν,
    toSeam_other x ρ μ hρ,orbit_commute]
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr he using 1
  abel

end XuGap.Su2Construction
end
