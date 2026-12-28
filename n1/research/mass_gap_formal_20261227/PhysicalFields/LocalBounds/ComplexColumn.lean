import LocalBounds.EuclideanPeriod
import LocalBounds.MeanForms
import LocalBounds.MiddleSlot
/-! Continue the same real diagonal action in the undotted and
the two dotted slots. Conjugating the complex parameter on the
dotted slots would incorrectly reverse the angular weight. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {V : Type} [AddCommGroup V] [Module ℂ V] {A : SL2 →* (V ≃ₗ[ℂ] V)}

theorem Compose.north_direction : direction UniformGradient.north 0 = 1 := by
  simp [UniformGradient.north,direction,ray,UniformGradient.axis,symbol,bar,EuclideanSpace.single_apply]

theorem Compose.north_diagonal (t : ℝ) :
    labBoost UniformGradient.north t = diagonalRapidity t := by
  apply dotted_ext
  · rw [(diagonal_columns t).1]
    exact lab_boost_axis north_direction t
  · rw [(diagonal_columns t).2]
    simpa only [UniformGradient.north,perp,map_zero,neg_zero,map_one] using
      lab_boost_partner north_direction t

def Compose.complexColumn (u : ℂ) (x : Z) : Z :=
  (Complex.exp (u/2) * x.1,Complex.exp (-(u/2)) * x.2)

theorem Compose.complex_column_real (t : ℝ) (x : Z) :
    complexColumn t x = spinorProduct (diagonalRapidity t : Mat2) x ∧
    complexColumn t x = dottedImage (diagonalRapidity t) x := by
  rw [diagonal_dotted]
  simp [complexColumn,spinorProduct,diagonalRapidity]

theorem Compose.entire_column {G : ℂ → Z →ₗ[ℂ] V} (a : ∀ x, entireFields (fun u => G u x))
    (x : Z) : entireFields (fun u => G u (complexColumn u x)) := by
  have e : (fun u => G u (complexColumn u x)) =
      fun u => Complex.exp (u/2) • G u (x.1,0) + Complex.exp (-(u/2)) • G u (0,x.2) := by
    funext u
    rw [← map_smul,← map_smul,← map_add]
    simp [complexColumn,Prod.smul_mk]
  rw [e]
  exact entire_add (entire_mul (differentiable_id.div_const 2).cexp (a _))
    (entire_mul (differentiable_id.div_const 2).neg.cexp (a _))

theorem Compose.entire_first (X : firstForm V) (x y z : Z) :
    entireFields (fun u => X (complexColumn u x) (complexColumn u y) (complexColumn u z)) := by
  apply entire_column (G:=fun u => X (complexColumn u x) (complexColumn u y))
  intro c
  apply entire_column (G:=fun u => (LinearMap.flip (X (complexColumn u x))) c)
  intro b
  exact entire_column (G:=fun _ => LinearMap.flip (LinearMap.flip X b) c)
    (fun _ => entire_const _) x

theorem Compose.imag_unique {f g : ℂ → V} (hf : entireFields f) (hg : entireFields g)
    (p : ∀ t : ℝ, f (imagAngle t) = g (imagAngle t)) (u : ℂ) : f u = g u := by
  have d : entireFields (fun z => f z - g z) := by
    intro l
    simpa only [map_sub] using (hf l).sub (hg l)
  exact sub_eq_zero.mp (entire_line Complex.I_ne_zero d (fun t => sub_eq_zero.mpr (p t)) u)

#print axioms XuGap.Compose.north_direction
#print axioms XuGap.Compose.north_diagonal
#print axioms XuGap.Compose.complex_column_real
#print axioms XuGap.Compose.entire_column
#print axioms XuGap.Compose.entire_first
#print axioms XuGap.Compose.imag_unique
end XuGap
