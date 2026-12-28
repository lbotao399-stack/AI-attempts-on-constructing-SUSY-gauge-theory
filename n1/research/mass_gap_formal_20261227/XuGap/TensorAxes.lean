import XuGap.TensorBasis

/-!
# The actual left generators on the algebraic point-field space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V] (B₀ : TensorBasis V)

def TensorBasis.axis {L : SpinPath} (A : TensorRate L) : Module.End ℂ V :=
  B₀.lift fun _ => A.gen _ _

def TensorBasis.central (a : B₀.L.copy → ℂ) : Module.End ℂ V :=
  B₀.lift fun k => a k • 1

theorem TensorBasis.axis_read {L : SpinPath} (A : TensorRate L)
    (k : B₀.L.copy) (x : B₀.space k) :
    B₀.axis A (B₀.inject k x) = B₀.inject k (A.gen _ _ x) :=
  B₀.lift_inject _ k x

theorem TensorBasis.central_read (a : B₀.L.copy → ℂ) (k : B₀.L.copy) (x : B₀.space k) :
    B₀.central a (B₀.inject k x) = a k • B₀.inject k x := by
  rw [central,B₀.lift_inject,LinearMap.smul_apply,Module.End.one_apply,map_smul]

def TensorBasis.leftSquare := B₀.central (fun k => spinCasimir (B₀.L.undotted k))
def TensorBasis.rightSquare := B₀.central (fun k => spinCasimir (B₀.L.dotted k))

theorem TensorBasis.square_formula :
    B₀.leftSquare =
      angularSquare (B₀.axis diagonalRate) (B₀.axis raisingRate) (B₀.axis loweringRate) := by
  apply B₀.ext
  intro k x
  simp only [leftSquare,B₀.central_read,angularSquare,LinearMap.add_apply,
    LinearMap.smul_apply,Module.End.mul_apply,B₀.axis_read]
  have h := congrArg (B₀.inject k) (slotAngularSquare x)
  simp only [angularSquare,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,
    map_smul,map_add] at h
  exact h.symm

#print axioms XuGap.TensorBasis.axis_read
#print axioms XuGap.TensorBasis.central_read
#print axioms XuGap.TensorBasis.square_formula

end XuGap
