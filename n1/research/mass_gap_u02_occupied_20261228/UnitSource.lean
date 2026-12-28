import XuGap.TwistedWord

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The empty coefficient and the normalized auxiliary source
-/

variable {I : Type}

def augmentation : Bra I →ₐ[ℂ] ℂ :=
  ExteriorAlgebra.lift ℂ ⟨(0 : Test I →ₗ[ℂ] ℂ),fun _ => zero_mul _⟩

def unitSource : Ket I := augmentation.toLinearMap

theorem unit_empty : unitSource (I := I) 1 = 1 := map_one augmentation

theorem unit_raw (u : Test I) (a : Bra I) : unitSource (raw u a) = 0 := by
  change augmentation (a * ExteriorAlgebra.ι ℂ u) = 0
  rw [map_mul,augmentation,ExteriorAlgebra.lift_ι_apply,LinearMap.zero_apply,mul_zero]

variable [Fintype I] {K : Matrix I I ℂ} {V : Ket I}

theorem killed (h : Auxiliary (-K) V) (f : Test I) (a : Bra I) :
    V (centered K f a) = 0 := by
  rw [centered_apply,map_add,h.descend,Matrix.vecMul_neg,map_neg (remove (I := I)),
    LinearMap.neg_apply,map_neg,neg_add_cancel]

theorem normalized_source (h : Auxiliary (-K) V) {P : Bra I}
    (t : Shear P (fun f => -(f ᵥ* K))) : times P (V.comp tilt) = unitSource := by
  apply blade_ext
  intro k f
  cases k with
  | zero =>
    rw [blade_nil,unit_empty]
    change V (tilt (sourceAction P 1)) = 1
    rw [t.empty,tilt_empty,h.vacuum]
  | succ k =>
    obtain ⟨g,v,rfl⟩ : ∃ (g : Fin k → Test I) (v : Test I), f = Fin.snoc g v :=
      ⟨Fin.init f, f (Fin.last k),(Fin.snoc_init_self f).symm⟩
    rw [blade_snoc,← raw_apply,unit_raw]
    change V (twisted P (raw v (blade g))) = 0
    rw [twisted_raw t,map_smul,killed h,smul_zero]

#print axioms XuGap.OriginalMeasure.Occupied.unit_empty
#print axioms XuGap.OriginalMeasure.Occupied.unit_raw
#print axioms XuGap.OriginalMeasure.Occupied.killed
#print axioms XuGap.OriginalMeasure.Occupied.normalized_source

end XuGap.OriginalMeasure.Occupied
