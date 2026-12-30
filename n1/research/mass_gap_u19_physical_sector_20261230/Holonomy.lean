import LatticeDag.PeriodicAlgebra
import XuGap.ActualU2APShiftPower

/-! Holonomy of P at the identity links. The gauge field on the cover is flat.
The spin is periodic. The two adjoint transitions have no common fixed colour.
The count of seam crossings follows ActualU2APShiftPower.coord_advancePow. -/
noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU2APShiftPower
open LatticeDag.Periodic
namespace PhysicalSector

variable {n : ℕ} [NeZero n]

theorem identity_flux_density (β : ℝ) : 0 < Magnetic.gaugeDensity β (identityConfig n) := by
  have e : Magnetic.lift (identityConfig n) = identityConfig (2*n) := by
    funext l
    simp [Magnetic.lift, identityConfig]
  unfold Magnetic.gaugeDensity
  rw [e]
  refine Finset.prod_pos fun x _ => Finset.prod_pos fun μ _ => Finset.prod_pos fun ν _ => ?_
  split
  · have p : plaquette (identityConfig (2*n)) (Magnetic.embed x) μ ν = (1 : Mat2) := by
      change (1 : Mat2) * 1 * star 1 * star 1 = 1
      simp
    rw [p, plaquetteWeight]
    exact mul_pos (Real.exp_pos _) collar_identity_positive
  · exact zero_lt_one

theorem identity_flux_commute (μ ν : Fin 4) :
    Commute (Magnetic.shift (identityConfig n) μ) (Magnetic.shift (identityConfig n) ν) := by
  by_cases h : μ = ν
  · subst ν; exact Commute.refl _
  unfold Commute SemiconjBy
  rw [LatticeDag.Periodic.shift_block, LatticeDag.Periodic.shift_block,
    blockShift_mul, blockShift_mul, advancePerm_comm]
  apply congrArg (blockShift _)
  funext x
  simp only [fiber, seamLink_eq, identityConfig, one_mul, advancePerm, Equiv.coe_fn_mk,
    step_other x h, step_other x (Ne.symm h), fiberColor_mul]
  unfold step
  split_ifs <;> simp only [adjoint_one, one_mul, mul_one, omega_comm μ ν]

theorem identity_flux_power (hn : 1 < n) (μ : Fin 4) (k : ℕ) :
    (Magnetic.shift (identityConfig n) μ)^k =
      blockShift ((advancePerm μ)^k) (fun x =>
        fiberColor (adMatrix (Magnetic.omega μ)) ^ (((coord x μ).val + k) / n)) := by
  induction k with
  | zero =>
    have e (x : Site n) : ((coord x μ).val + 0) / n = 0 := Nat.div_eq_of_lt (coord x μ).isLt
    simp only [pow_zero, e]
    exact (blockShift_one (P := Site n) (F := Fin 4 × Fin 3)).symm
  | succ k ih =>
    rw [pow_succ, ih, LatticeDag.Periodic.shift_block, blockShift_mul]
    have p : ((advancePerm (n := n) μ)^k).trans (advancePerm μ) = (advancePerm μ)^(k+1) := by
      rw [pow_succ']; rfl
    rw [p]
    apply congrArg (blockShift _)
    funext x
    symm
    rw [fiber, seamLink_eq, show identityConfig n ( ((advancePerm μ)^k) x, μ) = 1 from rfl,
      one_mul, step, coord_advancePow, ← Nat.add_assoc, Nat.add_div (by omega : 0 < n),
      Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, add_zero]
    have hh : ((coord x μ).val+k)%n < n := Nat.mod_lt _ (by omega)
    by_cases h : ((coord x μ).val+k)%n+1 = n
    · rw [if_pos h, if_pos (by omega : n ≤ ((coord x μ).val+k)%n+1), pow_succ]
    · rw [if_neg h, if_neg (by omega : ¬ n ≤ ((coord x μ).val+k)%n+1),
        adjoint_one, fiberColor_one, add_zero, mul_one]

theorem identity_flux_period (hn : 1 < n) (μ : Fin 4) :
    (Magnetic.shift (identityConfig n) μ)^n =
      blockShift (Equiv.refl (Site n)) (fun _ => fiberColor (adMatrix (Magnetic.omega μ))) := by
  rw [identity_flux_power hn, advancePow_n]
  have e (x : Site n) : ((coord x μ).val + n) / n = 1 := by
    rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (coord x μ).isLt, zero_add]
  simp only [e, pow_one]
  rfl

/- The two concrete calculations in Periodic.omega_comm, retaining the eigenvalues. -/
set_option maxHeartbeats 1200000 in
theorem fixed_colour_zero (v : Fin 3 → ℂ)
    (h : ∀ μ, adMatrix (Magnetic.omega μ) *ᵥ v = v) : v = 0 := by
  have d0 : adMatrix Magnetic.omega0 = Matrix.diagonal ![1, -1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 0 * colorBasis j *
      star (colorBasis 0)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have d1 : adMatrix Magnetic.omega1 = Matrix.diagonal ![-1, 1, -1] := by
    ext i j
    change ((-(1 / 2 : ℝ) * traceReal (colorBasis i * colorBasis 1 * colorBasis j *
      star (colorBasis 1)) : ℝ) : ℂ) = _
    fin_cases i <;> fin_cases j <;>
      simp [traceReal, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;> norm_num
  have h0 : adMatrix Magnetic.omega0 *ᵥ v = v := h 0
  have h1 : adMatrix Magnetic.omega1 *ᵥ v = v := h 1
  rw [d0] at h0
  rw [d1] at h1
  funext j
  have a := congrFun h0 j
  have b := congrFun h1 j
  have z (u : ℂ) (hu : -u = u) : u = 0 := by
    apply (mul_eq_zero.mp (show 2 * u = 0 by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hu.symm)).resolve_left
    norm_num
  fin_cases j <;> simp [Matrix.mulVec_diagonal] at a b ⊢
  · exact z _ b
  · exact z _ a
  · exact z _ a

theorem fixed_period_zero (hn : 1 < n) (w : Slot n → ℂ)
    (h : ∀ μ, (Magnetic.shift (identityConfig n) μ)^n *ᵥ w = w) : w = 0 := by
  funext i
  obtain ⟨x, s, c⟩ := i
  suffices (fun j => w (x,s,j)) = 0 from congrFun this c
  apply fixed_colour_zero
  intro μ
  funext j
  have e := congrFun (h μ) (x,s,j)
  rw [identity_flux_period hn, blockShift_mulVec, fiberColor_block, blockShift_mulVec] at e
  exact e

#print axioms PhysicalSector.identity_flux_density
#print axioms PhysicalSector.identity_flux_commute
#print axioms PhysicalSector.identity_flux_power
#print axioms PhysicalSector.identity_flux_period
#print axioms PhysicalSector.fixed_colour_zero
#print axioms PhysicalSector.fixed_period_zero
end PhysicalSector
