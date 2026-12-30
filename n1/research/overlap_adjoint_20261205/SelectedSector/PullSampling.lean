import SelectedSector.PullBasis
import SelectedSector.PullSite
import SelectedSector.AngularTests

/-! Preserve the exact output array, the response to a finite
experiment and the ordered reading in each pair of slots. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeOriginalFreeSpectator947
attribute [local instance] sphere_compact angularHilbert_finite
variable {W V I : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] W) {p : Separated (ProbeIndex I) V} {p₀ : Separated (ProbeIndex I) W}
    {d m k : ℕ} {tb : TensorBasis W} (w : TensorWindow tb m) (T : SiteData I W)
    (out : Fin k → W) {U : Submodule ℂ (NativeCanonicalCoordinates d m k)}

theorem pull_tensor (z : NativeCanonicalCoordinates d m k) (a : ModeInput d) (x y : SlotSpace m) :
    e (nativeCanonicalSlotTensor (fun j => e.symm (out j)) z a x y) =
      nativeCanonicalSlotTensor out z a x y := by
  simp only [nativeCanonicalSlotTensor,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.smulRight_apply,originalCoeffPair_apply,
    map_sum,map_smul,LinearEquiv.apply_symm_apply]

theorem pull_response (read : ∀ i v, p.eval i v = p₀.eval i (e v)) :
    response p (fun j => e.symm (out j)) U = response p₀ out U := by
  funext ⟨i,ω,x,y⟩
  apply LinearMap.ext
  intro z
  simp only [response,LinearMap.comp_apply,tensorRead,LinearMap.coe_mk,AddHom.coe_mk,
    read,pull_tensor]

theorem pull_observed (t : ℝ) :
    observed (family (pullSite e T)) (pullWindow e w) t = observed (family T) w t := by
  funext ⟨i,ω,x,y⟩
  simp only [observed,pullSite.family,pullWindow.restore]

theorem AngularTests.transport (read : ∀ i v, p.eval i v = p₀.eval i (e v))
    (a : AngularTests p₀ (family T) w out U) :
    AngularTests p (family (pullSite e T)) (pullWindow e w) (fun j => e.symm (out j)) U := by
  unfold AngularTests
  simp only [pull_response e out read,pull_observed]
  exact a

#print axioms XuGap.SelectedSector.pull_tensor
#print axioms XuGap.SelectedSector.pull_response
#print axioms XuGap.SelectedSector.pull_observed
#print axioms XuGap.SelectedSector.AngularTests.transport
end XuGap.SelectedSector
