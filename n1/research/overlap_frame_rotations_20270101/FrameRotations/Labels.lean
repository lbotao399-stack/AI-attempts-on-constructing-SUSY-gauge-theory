import FrameRotations.Correct
import LatticeDag.Split.Ring.Frame

/-! Restrict the actual polynomial label action to a level. The original rotation limit alone gives the exact equivalence at that level. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
namespace FrameRotations

variable {T : Theory} {M : Free} {F : Frame M T}

def action (l : LabelRotations T) (N : ℕ) : G →* Module.End ℂ (T.dim N) where
  toFun g := (T.rot g).restrict (fun v hv => l.rot_dim g N v hv)
  map_one' := by ext v; change T.rot 1 v = v; rw [map_one]; rfl
  map_mul' g h := by ext v; change T.rot (g*h) v = T.rot g (T.rot h v); rw [map_mul]; rfl

theorem polynomial (l : LabelRotations T) (N : ℕ) : PolRep (action l N) := by
  intro v m
  obtain ⟨f,rfl⟩ := LinearMap.exists_extend m
  obtain ⟨q,h⟩ := l.rot_poly v f
  exact ⟨q,fun g => h g.1 g.2⟩

def Limit (F : Frame M T) : Prop :=
  ∀ g N τ v x, Tendsto τ atTop atTop → F.To N τ v x →
    F.To N τ (fun i => T.rot g (v i)) (M.rot N g x)

theorem moving (l : LabelRotations T) (h : Limit F) (N : ℕ) :
    Moving (F.J N) (action l N) (M.rot N) := by
  intro g v x t
  obtain ⟨u,e,a⟩ := h g N id (fun i => (v i : T.L)) x tendsto_id
    ⟨v,fun _ => rfl,t⟩
  have r : u = fun i => action l N g (v i) := funext fun i => Subtype.ext (e i)
  rwa [r] at a

theorem same (l : LabelRotations T) (h : Limit F) (N : ℕ) :
    ∃ e : T.dim N ≃ₗ[ℂ] M.X N, ∀ g (V W : T.dim N), (W : T.L) = T.rot g V →
      e W = M.rot N g (e V) := by
  haveI : FiniteDimensional ℂ (T.dim N) :=
    FiniteDimensional.of_injective (F.J N 0).toLinearMap (F.J N 0).injective
  obtain ⟨e,d⟩ := equivalent (polynomial l N) (moving l h N)
  refine ⟨e,fun g V W a => ?_⟩
  rw [show W = action l N g V from Subtype.ext a]
  exact d g V

end FrameRotations

#print axioms FrameRotations.polynomial
#print axioms FrameRotations.moving
#print axioms FrameRotations.same
