import ChargeLimit.CenterProject
import ChargeLimit.CenterAmplitude

/-! Apply the projector to the centered response alone. Definite
external words select one charge pointwise on the index window. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Finite (letters MatrixZ sites rawWord)
variable {k : ℕ} {y : Fin k → Lattice N} {Z : MatrixZ} {l : Fin k → Paper.Field}

open Finite (IndexWindow EigenRow)
open Contact (turn)
open MeasureTheory

theorem select (hw : IndexWindow N c) (β : ℝ) {z : ℂ}
    (h : turn N X = z • X) (ho : odd A) (u : Bool)
    (U : GaugeField (N*2)) :
    coefficient β c U (X * part u A) =
      if z * phase u = 1 then coefficient β c U (X * A) else 0 := by
  by_cases he : z * phase u = 1
  · rw [if_pos he]
    conv_rhs => rw [← combine u A,mul_add,map_add,
      cancel hw β h (eigen (!u) ho) (reject z u he),add_zero]
  rw [if_neg he,cancel hw β h (eigen u ho) he]

def product (Y B : Mark N) := fun U => Y U * B U

def selectPart (u : Bool) (B : Mark N) := fun U => part u (B U)

theorem read_select (hw : IndexWindow N c) (β : ℝ)
    (he : ∀ i, EigenRow Z (l i)) (hy : Function.Injective y) (u : Bool)
    {B : Mark N} (ho : ∀ U, odd (B U)) :
    read β c (product (ext Z l y) (selectPart u B)) =
      if (∏ j, Finite.phase (l j)) * phase u = 1 then read β c (product (ext Z l y) B)
      else 0 := by
  have h (U) := select hw β (definite he hy U) (ho U) u U
  have e (Y : Mark N) : aux β c Y =
      ∫ U, coefficient β c U (Y U) ∂gaugeMeasure (N*2) := rfl
  rw [ratio,ratio,e,e,e]
  by_cases d : (∏ j, Finite.phase (l j)) * phase u = 1
  · simp only [product,selectPart,h,d,if_true]
  simp only [product,selectPart,h,if_neg d,MeasureTheory.integral_zero,zero_div]

end ChargeLimit.Center
