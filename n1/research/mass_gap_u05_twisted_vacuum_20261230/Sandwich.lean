import TwistedVacuum.Cone

/-! Matrix kernels on the two halves and their real diagonal readings. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {I Z : Type} [Fintype I]


abbrev Mat (I : Type) := Matrix I I ℂ

abbrev Map (I : Type) [Fintype I] := Mat I →L[ℝ] Mat I

def both (U V : Mat I) : Map I :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => U * X * Vᴴ
    map_add' := fun _ _ => by simp only [Matrix.mul_add,Matrix.add_mul]
    map_smul' := fun c X => by
      simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]
  }

theorem both_apply (U V X : Mat I) : both U V X = U * X * Vᴴ := rfl

theorem combine (U V R S X : Mat I) :
    both R S (both U V X) = both (R * U) (S * V) X := by
  simp only [both_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def reading (Y : Z → Z → Mat I) (L : Z → Mat I) (i : I) (x y : Z) : ℝ :=
  (both (L x) (L y) (Y x y) i i).re

def Squares (Y : Z → Z → Mat I) : Prop :=
  ∀ L i, Tested (reading Y L i)

theorem column (U : Z → Mat I) (i : I) :
    Tested (fun x y => ((U x * (U y)ᴴ) i i).re) := by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  exact tested_sum _ (fun k x y => (U x i k * star (U y i k)).re)
    (fun k => tested_re (fun x => U x i k))

theorem square_kernel (U : Z → Mat I) : Squares (fun x y => U x * (U y)ᴴ) := by
  intro L i
  unfold reading
  simpa only [both_apply,Matrix.conjTranspose_mul,Matrix.mul_assoc] using
    column (fun x => L x * U x) i

#print axioms TwistedVacuum.Mat
#print axioms TwistedVacuum.Map
#print axioms TwistedVacuum.both
#print axioms TwistedVacuum.both_apply
#print axioms TwistedVacuum.combine
#print axioms TwistedVacuum.reading
#print axioms TwistedVacuum.Squares
#print axioms TwistedVacuum.column
#print axioms TwistedVacuum.square_kernel

end TwistedVacuum
end
