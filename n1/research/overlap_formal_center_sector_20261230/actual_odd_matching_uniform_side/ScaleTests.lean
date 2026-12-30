import AngleRoot

/-! Two homogeneous inputs at zero holonomy. Errors shrink with the flux. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def ScaleTest (θ : ℝ) (W : WilsonFrame I) (u : I → ℂ) : Prop :=
  ∀ w, star u ⬝ᵥ w = 0 →
    (98/100*θ) * (star w ⬝ᵥ w).re ≤ tested (scalarLap W) w ∧
    (188/100*θ) * (star w ⬝ᵥ w).re - (90/100*θ) * tested (spinSelector W) w ≤
      tested (scalarLap W) w

def ShiftTest (θ : ℝ) (W : WilsonFrame I) (u : I → ℂ) : Prop :=
  ∀ w, star u ⬝ᵥ w = 0 →
    (81/100*θ) * (star w ⬝ᵥ w).re ≤ tested (scalarLap W) w ∧
    (162/100*θ) * (star w ⬝ᵥ w).re - (81/100*θ) * tested (spinSelector W) w ≤
      tested (scalarLap W) w

def ScaleTrial (θ : ℝ) (W : WilsonFrame I) (c : ℝ) (v : I → ℂ) : Prop :=
  98/100 ≤ c ∧ 0 < (star v ⬝ᵥ v).re ∧
    tested (shiftedSquare W c) v ≤ 3/2 * θ^2 * (star v ⬝ᵥ v).re

theorem weaken_scale {θ : ℝ} (hp : 0 < θ) {W : WilsonFrame I} {u : I → ℂ}
    (s : ScaleTest θ W u) : ShiftTest θ W u := by
  intro w hw
  obtain ⟨a,b⟩ := s w hw
  constructor <;> linarith [mul_nonneg hp.le (tested_nonneg w)]

variable [Nonempty I]

theorem pass_scale (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (W : WilsonFrame I) (safe : Safe W.H) (c : ℝ) (v : I → ℂ)
    (test : ScaleTrial θ W c v) :
    tested (ovEnergy W) v < θ/128 * (star v ⬝ᵥ v).re := by
  obtain ⟨hc,n,t⟩ := test
  have a := smul_le_smul_of_nonneg_left (weighted_sandwich W safe).1
    (by linarith : 0 ≤ 2*c)
  have b := tested_mono (a.trans (shift_tangent W safe c)) v
  rw [tested_smul,tested_smul] at b
  by_contra! f
  have pos := mul_pos hp n
  have h : 0 ≤ tested (ovEnergy W) v := by linarith
  linarith [mul_le_mul_of_nonneg_right hc h,mul_le_mul_of_nonneg_right hu pos.le]

theorem gap_scale (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)
    (W : WilsonFrame I) (safe : Safe W.H)
    (energy : (1-51/25*θ) • (1:Op I) + θ • bothPlanes W ≤ W.H * W.H)
    (u : I → ℂ) (s : ShiftTest θ W u) (w : I → ℂ) (hw : star u ⬝ᵥ w = 0) :
    θ/128 * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w := by
  have b := tested_mono (weighted_lower_at θ hp hu W safe _ _ (both_range W).1
    (both_range W).2 energy (both_spin W) (spinSelector_chir W)) w
  simp only [tested_sub,tested_add,tested_smul,tested_one] at b
  obtain ⟨first,second⟩ := s w hw
  have n := mul_nonneg hp.le (tested_nonneg w)
  have t : 0 ≤ tested (scalarLap W) w := by linarith
  linarith [mul_le_mul_of_nonneg_right hu t]

#print axioms weaken_scale
#print axioms pass_scale
#print axioms gap_scale
end Actual1655.EvenFlux
