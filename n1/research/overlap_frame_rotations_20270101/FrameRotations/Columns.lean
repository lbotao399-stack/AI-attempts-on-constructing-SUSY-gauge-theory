import FrameRotations.Invert

/-! Convergence on one fixed finite basis of the input suffices for all moving vectors and all cofinal index maps. This includes zero-dimensional spaces. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {W Y : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

def Columns (f : ℕ → W →ₗ[ℂ] Y) (L : W →ₗ[ℂ] Y) : Prop :=
  ∀ j, Tendsto (fun i => f i (Module.finBasis ℂ W j)) atTop (𝓝 (L (Module.finBasis ℂ W j)))

variable {f : ℕ → W →ₗ[ℂ] Y} {L : W →ₗ[ℂ] Y}

theorem columns (p : Columns f L) {τ : ℕ → ℕ} (u : Tendsto τ atTop atTop)
    {v : ℕ → W} {x : W} (t : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => f (τ i) (v i)) atTop (𝓝 (L x)) := by
  let b := Module.finBasis ℂ W
  have e (A : W →ₗ[ℂ] Y) (y : W) : A y = ∑ j, b.coord j y • A (b j) := by
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum,map_smul,Basis.coord_apply]
  rw [e L x]
  conv => arg 1; ext i; rw [e (f (τ i)) (v i)]
  exact tendsto_finset_sum _ fun j _ =>
    (((b.coord j).continuous_of_finiteDimensional.tendsto x).comp t).smul ((p j).comp u)

theorem Columns.all (p : Columns f L) (x : W) :
    Tendsto (fun i => f i x) atTop (𝓝 (L x)) :=
  columns p tendsto_id (v := fun _ => x) tendsto_const_nhds

end FrameRotations

#print axioms FrameRotations.columns
#print axioms FrameRotations.Columns.all
