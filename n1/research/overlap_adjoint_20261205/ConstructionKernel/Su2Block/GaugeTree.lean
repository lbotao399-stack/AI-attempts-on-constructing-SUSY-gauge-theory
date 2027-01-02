import Su2Block.Internal
import Su2Block.Entries

/-! Endpoint covariance of every tree and every ordered gauge product, including the wrapping product. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open SeaRoots

def roots (g : Frames (n*3)) : Frames n := fun x => g (cells n (x,0))

variable [NeZero n] (g : Frames (n*3)) (U : Config (n*3))

theorem tree_gauge (x : Site n) (u : Site 3) :
    tree (SeaRoots.gauge g U) x u =
      roots g x * tree U x u * (g (cells n (x,u)))⁻¹ := by
  have h₀ : segment 0 (fun i => (i,0,0,0)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have h₁ : segment 1 (fun i => (u.1,i,0,0)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have h₂ : segment 2 (fun i => (u.1,u.2.1,i,0)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  have h₃ : segment 3 (fun i => (u.1,u.2.1,u.2.2.1,i)) := by
    refine ⟨fun _ => rfl,?_⟩
    intro i j ν h
    fin_cases ν <;> first | rfl | exact (h rfl).elim
  rw [tree,leg_gauge g U x 0 _ h₀,leg_gauge g U x 1 _ h₁,leg_gauge g U x 2 _ h₂,
    leg_gauge g U x 3 _ h₃]
  simp only [tree,roots,mul_assoc,inv_mul_cancel_left]
  rfl

theorem path_gauge :
    path (SeaRoots.gauge g U) = SeaRoots.gauge (roots g) (path U) := by
  funext e
  have hg (i : Fin 3) : SeaRoots.gauge g U (piece e i) =
      g (piece e i).1 * U (piece e i) * (g (advance (piece e i).1 e.2))⁻¹ := rfl
  have hz : (piece e 0).1 = cells n (e.1,0) := by simp [piece,axis_zero]
  change SeaRoots.gauge g U (piece e 0) * SeaRoots.gauge g U (piece e 1) *
      SeaRoots.gauge g U (piece e 2) = _
  rw [hg,hg,hg,internal e 0 1 rfl,internal e 1 2 rfl,last,hz]
  simp only [SeaRoots.gauge,path,roots,mul_assoc,inv_mul_cancel_left]

theorem transport_gauge (y : Site (n*3)) :
    transport (SeaRoots.gauge g U) y =
      roots g ((cells n).symm y).1 * transport U y * (g y)⁻¹ := by
  obtain ⟨⟨x,u⟩,rfl⟩ := (cells n).surjective y
  rw [transport_tree,transport_tree,Equiv.symm_apply_apply,tree_gauge]

end XuGap.Su2Construction.Block
end
