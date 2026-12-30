import Recon.Proof.FluxNonneg
import Mathlib

/-! Vacuum energy §3. Flat P has periodic spin, not the
four AP signs of ActualU2APShiftPower. Count the colour seams
on each lifted step before taking the power. -/
noncomputable section
open Set Filter Topology MeasureTheory LatticeGap
open scoped Matrix Matrix.L2OpNorm BigOperators
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01 ActualU1WilsonFrameU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1AdjointAlgebraU01 ActualU2GaugeMass ActualU2APShiftPower
open LatticeDag.Periodic
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem flux_fiber (x : Site n) (μ : Fin 4) :
    fiber (identityConfig n) μ x =
      if (coord x μ).val+1 = n then fiberColor (adMatrix (Magnetic.omega μ)) else 1 := by
  rw [fiber,seamLink_eq,identityConfig,one_mul,step]
  split
  · rfl
  · rw [adjoint_one,fiberColor_one]

theorem flux_shift_power (hn : 1 < n) (μ : Fin 4) (k : ℕ) :
    (Magnetic.shift (identityConfig n) μ)^k =
    blockShift ((advancePerm μ)^k) (fun x =>
      fiberColor (adMatrix (Magnetic.omega μ)) ^ (((coord x μ).val + k) / n)) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.add_zero,Nat.div_eq_of_lt (coord _ μ).isLt]
    exact (blockShift_one (P := Site n) (F := Fin 4 × Fin 3)).symm
  | succ k ih =>
    rw [pow_succ,ih,LatticeDag.Periodic.shift_block,blockShift_mul]
    have hp : ((advancePerm (n := n) μ)^k).trans (advancePerm μ) = (advancePerm μ)^(k+1) := by
      rw [pow_succ']; rfl
    rw [hp]
    apply congrArg (blockShift ((advancePerm (n := n) μ)^(k+1)))
    funext x
    rw [flux_fiber,coord_advancePow,← Nat.add_assoc]
    conv_rhs => rw [Nat.add_div (by omega : 0<n), Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn,add_zero]
    have hh : ((coord x μ).val+k)%n<n := Nat.mod_lt _ (by omega)
    by_cases h : ((coord x μ).val+k)%n+1=n
    · rw [if_pos h,if_pos (by omega : n≤((coord x μ).val+k)%n+1),pow_succ]
    · rw [if_neg h,if_neg (by omega : ¬n≤((coord x μ).val+k)%n+1),add_zero,mul_one]

theorem flux_holonomy (hn : 1 < n) (μ : Fin 4) :
    (Magnetic.shift (identityConfig n) μ)^n =
      blockShift (1 : Equiv.Perm (Site n)) (fun _ => fiberColor (adMatrix (Magnetic.omega μ))) := by
  rw [flux_shift_power hn,advancePow_n]
  apply congrArg (blockShift (1 : Equiv.Perm (Site n)))
  funext x
  rw [Nat.add_div_right _ (by omega : 0<n), Nat.div_eq_of_lt (coord x μ).isLt,zero_add,pow_one]

#print axioms XuGap.SelectedSector.flux_fiber
#print axioms XuGap.SelectedSector.flux_shift_power
#print axioms XuGap.SelectedSector.flux_holonomy
end XuGap.SelectedSector
