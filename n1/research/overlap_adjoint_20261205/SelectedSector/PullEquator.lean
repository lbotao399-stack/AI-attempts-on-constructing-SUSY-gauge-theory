import SelectedSector.PullSampling
import SelectedSector.TablePull

/-! The auxiliary equal-time table need not coincide with the
angular reconstruction. Its finite length and coefficients are
the same on each faithful chart. -/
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
variable {α : Type} {ρ : SphereLaw} {G : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A : AngleModes ρ G E₀} {R : SlotTable E₀ W m}

theorem pull_synthesis (R : SlotTable E₀ W m) (a : ℂ × E₀) (x y : SlotSpace m)
    (t : ℝ) :
    e (synthesis (pullSlots e R) a x y (fun j => (pullSlots e R).c j t)) =
      synthesis R a x y (fun j => R.c j t) := by
  simp only [synthesis,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact congrArg ((R.c j t) • ·) (e.apply_symm_apply _)

theorem Equator.transport (read : ∀ i v, p.eval i v = p₀.eval i (e v))
    (a : Equator p₀ (family T) w A R) :
    Equator p (family (pullSite e T)) (pullWindow e w) A (pullSlots e R) := by
  intro ω hω x y i
  simp only [pull_observed,read,pull_synthesis]
  exact a ω hω x y i

#print axioms XuGap.SelectedSector.pull_synthesis
#print axioms XuGap.SelectedSector.Equator.transport
end XuGap.SelectedSector
