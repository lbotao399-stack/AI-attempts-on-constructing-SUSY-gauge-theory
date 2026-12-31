import YM.CF.Cubes.Refine
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-! Actual doubled-gauge retained link derivative at any author's scale.
This is a local, literal Cube.links identity, not an interchange of the
author's doubled probability law with a one-time hard-two history. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Cube
open YM Lattice Lat SU
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] opCStarAlgebra

variable {n : Side}

theorem actualAuthorCubeLinkDerivative432
    (V : ℝ → RLink (More n) SU.E) (x : Site n) (i : Axis)
    (a b : Op SU.F)
    (h₀ : SU.fund (V 0 (node x,i)) = 1)
    (h₁ : SU.fund (V 0 (node x+step i,i)) = 1)
    (ha : HasDerivAt (fun t => SU.fund (V t (node x,i))) a 0)
    (hb : HasDerivAt (fun t => SU.fund (V t (node x+step i,i))) b 0) :
    HasDerivAt (fun t => SU.fund (links (V t) (x,i))) (a+b) 0 := by
  simpa [links,SU.fund_mul,h₀,h₁] using ha.mul hb

/-- The ordinary full second derivative, not divided by 2. The cross
term has the true order of the two stored positive fine half links. -/
theorem actualAuthorCubeLinkSecondDerivative432
    (V : ℝ → RLink (More n) SU.E) (x : Site n) (i : Axis)
    (a₁ b₁ : ℝ → Op SU.F) (a₂ b₂ : Op SU.F)
    (h₀ : SU.fund (V 0 (node x,i)) = 1)
    (h₁ : SU.fund (V 0 (node x+step i,i)) = 1)
    (ha : ∀ t, HasDerivAt (fun t' => SU.fund (V t' (node x,i))) (a₁ t) t)
    (hb : ∀ t, HasDerivAt (fun t' => SU.fund (V t' (node x+step i,i))) (b₁ t) t)
    (haa : HasDerivAt a₁ a₂ 0) (hbb : HasDerivAt b₁ b₂ 0) :
    HasDerivAt (deriv (fun t => SU.fund (links (V t) (x,i))))
      (a₂ + b₂ + (2:ℕ) • (a₁ 0 * b₁ 0)) 0 := by
  have he : deriv (fun t => SU.fund (links (V t) (x,i))) =
      fun t => a₁ t * SU.fund (V t (node x+step i,i)) +
        SU.fund (V t (node x,i)) * b₁ t := by
    funext t
    have hd := (ha t).mul (hb t)
    simpa [links,SU.fund_mul] using hd.deriv
  rw [he]
  have hd := (haa.mul (hb 0)).add ((ha 0).mul hbb)
  simp only [h₀,h₁,mul_one,one_mul] at hd
  convert hd using 1 <;> abel

end YM.CF.Cube
#print axioms YM.CF.Cube.actualAuthorCubeLinkDerivative432
#print axioms YM.CF.Cube.actualAuthorCubeLinkSecondDerivative432
