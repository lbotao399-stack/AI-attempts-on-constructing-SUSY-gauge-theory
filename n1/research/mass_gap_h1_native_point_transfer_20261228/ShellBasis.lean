import D4Bridge.MovingRows

/-! Only test a basis of the image of the first charge. No finite-dimensionality of its domain is required. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup X] [Module ℂ X] (b : X →ₗ[ℂ] E)

def chargeBasis := Module.finBasis ℂ (LinearMap.range b)

theorem listed_range {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : E →ₗ[ℂ] V) (D : Submodule ℂ V)
    (h : ∀ k, L (chargeBasis b k) ∈ D) :
    ∀ y, L (b y) ∈ D := by
  intro y
  let z : LinearMap.range b := ⟨b y,y,rfl⟩
  change (L.comp (LinearMap.range b).subtype) z ∈ D
  rw [← (chargeBasis b).sum_repr z,map_sum]
  exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact D.smul_mem _ (h i)

theorem shell_basis {I : Type} {P : Separated I E}
    {α : Type} {l : Filter α} [l.NeBot] (M : MovingProbes P l) (m : E →ₗ[ℂ] ℂ)
    (h : ∀ k, Nonempty (ClosedShell (listedMoving M) (chargeBasis b k) m)) :
    ∀ y, m (b y) = 0 := by
  have hm := listed_range b m ⊥ (fun k => (h k).some.vanish)
  exact fun y => hm y

#print axioms XuGap.NativeSchwartz.chargeBasis
#print axioms XuGap.NativeSchwartz.listed_range
#print axioms XuGap.NativeSchwartz.shell_basis
end XuGap.NativeSchwartz
