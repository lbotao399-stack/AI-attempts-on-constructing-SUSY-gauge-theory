import XuGap.HookPair
import XuGap.HookSplit

/-!
# Reality on fields and compatibility of the projection with linear testing
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : ℂ →+* ℂ}

def tensorMap (L : V →ₛₗ[σ] W) (B : Tensor3 V) : Tensor3 W :=
  fun x y z => L (B x y z)

theorem spinMetric_map (σ : ℂ →+* ℂ) (x y : SpinSlot) :
    σ (spinMetric x y) = spinMetric x y := by
  simp [spinMetric,spinEps,apply_ite σ]

theorem hookProject_map (L : V →ₛₗ[σ] W) (B : Tensor3 V) :
    tensorMap L (hookProject B) = hookProject (tensorMap L B) := by
  funext x y z
  simp only [tensorMap,hookProject,spinTrace,hookSkew,map_smulₛₗ,map_sub,map_add,
    map_div₀,map_one,map_ofNat,spinMetric_map]

theorem hookRaw_map (L : V →ₛₗ[σ] W) (T U : Tensor3 V) (c l : ℂ) :
    tensorMap L (hookRaw T U c l) =
      hookRaw (tensorMap L T) (tensorMap L U) (σ c) (σ l) := by
  funext x y z
  simp only [tensorMap,hookRaw,hookStar,hookExterior,map_smulₛₗ,map_add,map_sub]

theorem hookRead_map (L : V →ₗ[ℂ] W) (B : Tensor3 V) (i : Fin 2) (z : WeylPair) :
    L (hookRead B i z) = hookRead (tensorMap L B) i z := by
  rw [hookRead,spinCube_map]
  simp only [hookRead,hookPart,map_sub]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D} {τ : Type*}

end XuGap
