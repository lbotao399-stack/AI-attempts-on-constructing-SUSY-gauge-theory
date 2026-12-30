import FdLayerPair

/-!
# Conjugate linearity of the Euclidean insertion in its testing vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I} {K : I → I → ℂ}
variable {τ : ℝ} {f : Test} {u i b e : I} {D : Set I}

theorem layer_add (B : T.U.BorelCalculus) (A : MatrixForm T) (τ : ℝ) (V : T.L)
    (f : Test) (v w y : T.U.smooth) :
    layerPair B A τ V f v (w+y) = layerPair B A τ V f v w + layerPair B A τ V f v y := by
  funext t
  simp only [Pi.add_apply,layerPair,Submodule.coe_add,map_add]
  split <;> simp

theorem layer_sub (B : T.U.BorelCalculus) (A : MatrixForm T) (τ : ℝ) (V : T.L)
    (f : Test) (v w y : T.U.smooth) :
    layerPair B A τ V f v (w-y) = layerPair B A τ V f v w - layerPair B A τ V f v y := by
  funext t
  simp only [Pi.sub_apply,layerPair,Submodule.coe_sub,map_sub]
  split <;> simp

theorem layer_smul (B : T.U.BorelCalculus) (A : MatrixForm T) (τ : ℝ) (V : T.L)
    (f : Test) (v : T.U.smooth) (c : ℂ) (w : T.U.smooth) :
    layerPair B A τ V f v (c • w) = fun t => conj c * layerPair B A τ V f v w t := by
  funext t
  simp only [layerPair,Submodule.coe_smul,map_smul,map_smulₛₗ]
  split <;> simp

#print axioms FieldReconstruction.layer_add
#print axioms FieldReconstruction.layer_sub
#print axioms FieldReconstruction.layer_smul
end FieldReconstruction
