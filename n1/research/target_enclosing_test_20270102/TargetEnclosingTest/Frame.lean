import TargetEnclosingTest.Axis
import WardLib.Turn

/-! An explicit Spin(4) family in the paper coordinates. Each matrix acts on the left only. The time readings on four different parameters form a rescaled Vandermonde system. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
open scoped Matrix
open GoT.WardProof
def poleVector (t : ℝ) : E4 := !₂[1, -t, -(t^2), -(t^3)]

theorem poleVector_ne (t : ℝ) : poleVector t ≠ 0 := by
  intro b
  have h := congrArg (fun v : E4 => v 0) b
  simp [poleVector] at h

def unitVector (t : ℝ) : E4 := ‖poleVector t‖⁻¹ • poleVector t

theorem unitVector_norm (t : ℝ) : ‖unitVector t‖ = 1 := by
  rw [unitVector,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀
    (norm_ne_zero_iff.mpr (poleVector_ne t))]

def spin (t : ℝ) : SL2 := Pole.A _ (unitVector_norm t)

theorem spin_unitary (t : ℝ) : (spin t).1 ∈ unitary M2 :=
  Pole.A_unitary _ (unitVector_norm t)

def turn (t : ℝ) : E4 ≃ₗᵢ[ℝ] E4 :=
  let L : E4 →ₗᵢ[ℝ] E4 := ⟨Turn.lm (unitVector t), fun x => by
    have b := congrArg Matrix.det (Turn.euc_lm (unitVector t) x)
    rw [Matrix.det_mul,Pole.euc_det (unitVector_norm t),one_mul,Turn.det_euc,Turn.det_euc,
      Complex.ofReal_inj] at b
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b⟩
  L.toLinearIsometryEquiv rfl

theorem spin_law (t : ℝ) (x : E4) :
    euc (turn t x) = (spin t).1 * euc x * ((1 : SL2).1)ᵀ := by
  rw [show (1 : SL2).1 = 1 from rfl,Matrix.transpose_one,mul_one]
  exact Turn.euc_lm _ _

theorem time_row (t : I4 → ℝ) (x : E4) (i : I4) :
    (Matrix.vandermonde t).mulVec x i =
      ‖poleVector (t i)‖ * turn (t i) x 0 := by
  change _ = _ * Turn.lm (unitVector (t i)) x 0
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  have h := norm_ne_zero_iff.mpr (poleVector_ne (t i))
  simp only [Matrix.vandermonde_apply,Turn.lm,LinearMap.coe_mk,AddHom.coe_mk,
    unitVector,PiLp.smul_apply,smul_eq_mul]
  generalize eq : ‖poleVector (t i)‖ = w at *
  simp [poleVector]
  field_simp

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.poleVector
#print axioms TargetEnclosingTest.poleVector_ne
#print axioms TargetEnclosingTest.unitVector
#print axioms TargetEnclosingTest.unitVector_norm
#print axioms TargetEnclosingTest.spin
#print axioms TargetEnclosingTest.spin_unitary
#print axioms TargetEnclosingTest.turn
#print axioms TargetEnclosingTest.spin_law
#print axioms TargetEnclosingTest.time_row
