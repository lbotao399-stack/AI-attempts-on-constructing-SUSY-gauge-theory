import TrialBound
import GWOne
import SpinSelector

/-! Convert the two sparse estimates and Wilson square inequality into
a true nullity statement. No index or overlap residual is an input. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def tested (M : Op I) (w : I → ℂ) : ℝ := (star w ⬝ᵥ M *ᵥ w).re

omit [DecidableEq I] in
theorem tested_mono {A B : Op I} (h : A ≤ B) (w : I → ℂ) :
    tested A w ≤ tested B w := by
  have m := (Matrix.le_iff.mp h).re_dotProduct_nonneg w
  rw [Matrix.sub_mulVec,dotProduct_sub,map_sub,sub_nonneg] at m
  exact m

omit [DecidableEq I] in
theorem tested_smul (r : ℝ) (M : Op I) (w : I → ℂ) :
    tested (r • M) w = r * tested M w := by
  rw [tested,tested,Matrix.smul_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul]

omit [DecidableEq I] in
theorem tested_add (A B : Op I) (w : I → ℂ) :
    tested (A+B) w = tested A w + tested B w := by
  simp only [tested,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

omit [DecidableEq I] in
theorem tested_sub (A B : Op I) (w : I → ℂ) :
    tested (A-B) w = tested A w - tested B w := by
  simp only [tested,Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem tested_one (w : I → ℂ) : tested 1 w = (star w ⬝ᵥ w).re := by
  rw [tested,Matrix.one_mulVec]

theorem tested_nonneg (w : I → ℂ) : 0 ≤ (star w ⬝ᵥ w).re := by
  have x := tested_mono (zero_le_one : (0:Op I) ≤ 1) w
  rw [tested_one,tested,Matrix.zero_mulVec,dotProduct_zero,Complex.zero_re] at x
  exact x

def ScalarTest (W : WilsonFrame I) (u : I → ℂ) : Prop :=
  ∀ w, star u ⬝ᵥ w = 0 →
    (156/10000:ℝ) * (star w ⬝ᵥ w).re ≤ tested (scalarLap W) w ∧
    (306/10000:ℝ) * (star w ⬝ᵥ w).re - (15/1000:ℝ) * tested (spinSelector W) w ≤
      tested (scalarLap W) w

def TrialTest (W : WilsonFrame I) (v : I → ℂ) : Prop :=
  tested (shiftedSquare W (63/64)) v < (1/100000:ℝ) * (star v ⬝ᵥ v).re

variable [Nonempty I]

theorem trial_pass (W : WilsonFrame I) (h : Safe W.H) (v : I → ℂ) (trial : TrialTest W v) :
    tested (ovEnergy W) v < 1/10000 * (star v ⬝ᵥ v).re := by
  have bound := tested_mono (shifted_upper W h) v
  rw [tested_smul] at bound
  unfold TrialTest at trial
  linarith [tested_nonneg v]

theorem scalar_pass (W : WilsonFrame I) (h : Safe W.H) (B : Op I)
    (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I))
    (energy : (967/1000:ℝ) • (1:Op I) + (15/1000:ℝ) • B ≤ W.H * W.H)
    (spin : spinSelector W - (2:ℝ) • scalarLap W ≤ B)
    (u : I → ℂ) (s : ScalarTest W u) (w : I → ℂ) (hw : star u ⬝ᵥ w = 0) :
    1/10000 * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w := by
  have b := tested_mono (weighted_lower W h B _ lo hi energy spin (spinSelector_chir W)) w
  simp only [tested_sub,tested_add,tested_smul,tested_one] at b
  obtain ⟨first,second⟩ := s w hw
  linarith [tested_nonneg w]

theorem sharp_one (W : WilsonFrame I) (h : Safe W.H) (B : Op I)
    (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I))
    (energy : (967/1000:ℝ) • (1:Op I) + (15/1000:ℝ) • B ≤ W.H * W.H)
    (spin : spinSelector W - (2:ℝ) • scalarLap W ≤ B)
    (u v : I → ℂ) (s : ScalarTest W u) (trial : TrialTest W v) :
    Module.finrank ℂ W.overlap.mulVecLin.ker = 1 :=
  gw_one W h (1/10000) (by norm_num) (by norm_num) u v (trial_pass W h v trial)
    (scalar_pass W h B lo hi energy spin u s)

#print axioms tested_mono
#print axioms tested_smul
#print axioms tested_add
#print axioms tested_sub
#print axioms tested_one
#print axioms tested_nonneg
#print axioms trial_pass
#print axioms scalar_pass
#print axioms sharp_one
end Actual1655.EvenFlux
