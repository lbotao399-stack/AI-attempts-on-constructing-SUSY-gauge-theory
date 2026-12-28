import XuGap.SourceExterior
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Right creation and contraction in the physical test space

The bilinear pairing is used for complex source rows.
Conjugation is supplied on the partner test when needed.
-/

open ExteriorAlgebra
variable {I : Type}

def raw : Test I →ₗ[ℂ] Acting I where
  toFun u := LinearMap.mulRight ℂ (gen u)
  map_add' u v := by
    apply LinearMap.ext
    intro a
    change a * ι ℂ (u + v) = a * ι ℂ u + a * ι ℂ v
    rw [map_add,mul_add]
  map_smul' c u := by
    apply LinearMap.ext
    intro a
    change a * ι ℂ (c • u) = c • (a * ι ℂ u)
    rw [map_smul,Algebra.mul_smul_comm]

theorem raw_apply (u : Test I) (a : Bra I) : raw u a = a * gen u := rfl

theorem raw_anti (u v : Test I) (a : Bra I) :
    raw v (raw u a) = - raw u (raw v a) := by
  rw [eq_neg_iff_add_eq_zero]
  simp only [raw_apply,gen,mul_assoc,← mul_add,ι_add_mul_swap,mul_zero]

variable [Fintype I]

def pairing : Test I →ₗ[ℂ] Module.Dual ℂ (Test I) where
  toFun z :=
    { toFun := fun u => z ⬝ᵥ u
      map_add' := fun u v => dotProduct_add z u v
      map_smul' := fun c u => dotProduct_smul c z u }
  map_add' s t := LinearMap.ext fun u => add_dotProduct s t u
  map_smul' c z := LinearMap.ext fun u => smul_dotProduct c z u

def remove : Test I →ₗ[ℂ] Acting I :=
  (CliffordAlgebra.contractRight (Q := (0 : QuadraticForm ℂ (Test I)))).flip.comp pairing

theorem remove_empty (z : Test I) : remove z 1 = 0 :=
  CliffordAlgebra.contractRight_one 0 (pairing z)

theorem remove_raw (z u : Test I) (a : Bra I) :
    remove z (raw u a) = (z ⬝ᵥ u) • a - raw u (remove z a) :=
  CliffordAlgebra.contractRight_mul_ι (pairing z) u a

theorem remove_anti (z t : Test I) (a : Bra I) :
    remove z (remove t a) = - remove t (remove z a) := by
  exact CliffordAlgebra.contractRight_comm (pairing t) (pairing z) a

#print axioms XuGap.OriginalMeasure.Occupied.raw_apply
#print axioms XuGap.OriginalMeasure.Occupied.raw_anti
#print axioms XuGap.OriginalMeasure.Occupied.remove_empty
#print axioms XuGap.OriginalMeasure.Occupied.remove_raw
#print axioms XuGap.OriginalMeasure.Occupied.remove_anti

end XuGap.OriginalMeasure.Occupied
