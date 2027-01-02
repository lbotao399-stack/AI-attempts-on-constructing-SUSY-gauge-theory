import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
set_option autoImplicit false
noncomputable section
namespace Paper.WickNaturality
open CliffordAlgebra
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (L : V→ₗ[ℂ] W) (B : LinearMap.BilinForm ℂ V) (C : LinearMap.BilinForm ℂ W)
variable (hB : B.toQuadraticMap=(0:QuadraticForm ℂ V)-0)
variable (hC : C.toQuadraticMap=(0:QuadraticForm ℂ W)-0)
variable (h : ∀ u v,C (L u) (L v)=B u v)

/-- Exact contact contraction naturality, including different finite
basis types. This is not a multiplicative Wick map. The only input
is preservation of the signed bilinear contact. -/
lemma contract_natural (u : V) (F : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map L (contractLeft (B u) F) =
      contractLeft (C (L u)) (ExteriorAlgebra.map L F) := by
  induction F using CliffordAlgebra.left_induction with
  | algebraMap c=>simp [contractLeft_algebraMap]
  | add F G hF hG=>simp [map_add,hF,hG]
  | ι_mul F v hF=>
    rw [contractLeft_ι_mul,map_sub,map_smul,map_mul,ExteriorAlgebra.map_apply_ι,
      map_mul,ExteriorAlgebra.map_apply_ι,contractLeft_ι_mul,hF,h]

lemma changeForm_natural (F : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map L (changeForm hB F)=changeForm hC (ExteriorAlgebra.map L F) := by
  induction F using CliffordAlgebra.left_induction with
  | algebraMap c=>simp [changeForm_algebraMap]
  | add F G hF hG=>simp [map_add,hF,hG]
  | ι_mul F v hF=>
    rw [changeForm_ι_mul,map_sub,map_mul,ExteriorAlgebra.map_apply_ι,
      map_mul,ExteriorAlgebra.map_apply_ι,changeForm_ι_mul,contract_natural L B C h,hF]

lemma reverse_natural (F : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map L (reverse F)=reverse (ExteriorAlgebra.map L F) := by
  induction F using CliffordAlgebra.left_induction with
  | algebraMap c=>simp [reverse.commutes]
  | add F G hF hG=>simp [map_add,hF,hG]
  | ι_mul F v hF=>
    rw [reverse.map_mul,reverse_ι,map_mul,ExteriorAlgebra.map_apply_ι,hF,
      map_mul,ExteriorAlgebra.map_apply_ι,reverse.map_mul,reverse_ι]

/-- Forward normal ordering commutes with all contact-preserving
linear field changes; each contraction is transported with its
original sign. In particular onsite gauge rotations are allowed
once their exact signed-contact congruence is proved. -/
theorem normal_natural (F : ExteriorAlgebra ℂ V) :
    ExteriorAlgebra.map L (reverse (changeForm hB (reverse F))) =
      reverse (changeForm hC (reverse (ExteriorAlgebra.map L F))) := by
  rw [reverse_natural L,changeForm_natural L B C hB hC h,reverse_natural L]

end Paper.WickNaturality
