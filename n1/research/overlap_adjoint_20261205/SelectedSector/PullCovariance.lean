import SelectedSector.PullSampling
import SelectedSector.PhysicalCovariance

/-! An exact equivalence for the entire space of admissible
coefficient arrays. No assertion is needed about a preferred
reconstruction or a preferred factorization in either chart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2200000

open NativeOriginalFreeSpectator947
attribute [local instance] sphere_compact angularHilbert_finite
variable {W V I : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] W) {p : Separated (ProbeIndex I) V} {p₀ : Separated (ProbeIndex I) W}
    {d m k : ℕ} {tb : TensorBasis W} (w : TensorWindow tb m) (T : SiteData I W)
    (out : Fin k → W) {U : Submodule ℂ (NativeCanonicalCoordinates d m k)}
variable {L : Type} [Group L] {a : L →* Module.End ℂ V} {b : L →* Module.End ℂ W}
    {X : L → CartMatrix}

theorem pull_compress (act : ∀ g v, e (a g v) = b g (e v)) (g : L) (x : SlotSpace m) :
    (pullWindow e w).compress (a g) x = w.compress (b g) x := by
  simp only [TensorWindow.compress,LinearMap.comp_apply,pullWindow.read,act,pullWindow.restore]

theorem pull_covariance (act : ∀ g v, e (a g v) = b g (e v))
    (z : NativeCanonicalCoordinates d m k) :
    PhysicalCovariance a X (pullWindow e w)
      (nativeCanonicalSlotTensor (fun j => e.symm (out j)) z) ↔
    PhysicalCovariance b X w (nativeCanonicalSlotTensor out z) := by
  unfold PhysicalCovariance
  refine forall_congr' fun g => forall_congr' fun p => forall_congr' fun x =>
    forall_congr' fun y => ?_
  rw [←e.injective.eq_iff,act,pull_tensor,pull_tensor,
    pull_compress e w act,pull_compress e w act]

#print axioms XuGap.SelectedSector.pull_compress
#print axioms XuGap.SelectedSector.pull_covariance
end XuGap.SelectedSector
