import XuGap.HookIdentity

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

theorem PointMultiplet.real_tensor (F : PointMultiplet S V τ) (T : SpinStress V)
    (κ : ℝ) {l : ℂ} (hl : l = Complex.I ∨ l = -Complex.I)
    (L : V →ₛₗ[starRingEnd ℂ] V)
    (hd : ∀ i j v, L (F.deriv i j v) = F.deriv j i (L v))
    (hj : ∀ i j, L (F.J i j) = F.J j i)
    (ht : ∀ x y, L (T x y) = T x.swap y.swap) :
    tensorMap L (F.tensor T κ l) = hookFlip (F.tensor T κ l) := by
  have g : conj l = -l := by rcases hl with rfl | rfl <;> simp
  have a : tensorMap L (F.rightHook.stress T) = hookFlip (F.rightHook.stress T) := by
    funext x y z
    simp only [tensorMap,hookFlip,HookFrame.stress,PointMultiplet.rightHook,hd,ht,
      Prod.fst_swap,Prod.snd_swap]
  have b : tensorMap L F.rightHook.axial = hookFlip F.rightHook.axial := by
    funext x y z
    simp only [tensorMap,hookFlip,HookFrame.axial,PointMultiplet.rightHook,hd,hj,
      Prod.fst_swap,Prod.snd_swap]
  rw [PointMultiplet.tensor,PointMultiplet.rawTensor,hookProject_map,
    hookRaw_map,a,b,hookCoeff_real κ hl,g,hookProject_flip,hookRaw_flip]

#print axioms XuGap.spinMetric_map
#print axioms XuGap.hookProject_map
#print axioms XuGap.hookRaw_map
#print axioms XuGap.hookRead_map
#print axioms XuGap.PointMultiplet.real_tensor

end XuGap
