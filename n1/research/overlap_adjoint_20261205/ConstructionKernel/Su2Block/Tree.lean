import Su2Block.Spin
import SeaRoots.Orientation

/-! Each path starts at the fundamental root. The four segments go in increasing order and have length zero, one or two. -/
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

def leg (U : Config (n*3)) (x : Site n) (μ : Fin 4) (v : Fin 3 → Site 3) (i : Fin 3) : SU2 :=
  if i = 0 then 1 else if i = 1 then U (cells n (x,v 0),μ)
    else U (cells n (x,v 0),μ) * U (cells n (x,v 1),μ)

def tree (U : Config (n*3)) (x : Site n) (u : Site 3) : SU2 :=
  leg U x 0 (fun i => (i,0,0,0)) u.1 *
  leg U x 1 (fun i => (u.1,i,0,0)) u.2.1 *
  leg U x 2 (fun i => (u.1,u.2.1,i,0)) u.2.2.1 *
  leg U x 3 (fun i => (u.1,u.2.1,u.2.2.1,i)) u.2.2.2

def transport (U : Config (n*3)) : Frames (n*3) :=
  fun y => tree U ((cells n).symm y).1 ((cells n).symm y).2

def average (U : Config (n*3)) : Matrix (Slot n) (Slot (n*3)) ℂ :=
  collapse n * frame (transport U)

theorem tree_root (U : Config (n*3)) (x : Site n) : tree U x 0 = 1 := by
  simp [tree,leg]

theorem transport_tree (U : Config (n*3)) (x : Site n) (u : Site 3) :
    transport U (cells n (x,u)) = tree U x u := by
  simp [transport]

theorem transport_continuous (n : ℕ) : Continuous (transport (n:=n)) := by
  have hl (x : Site n) (μ : Fin 4) (v : Fin 3 → Site 3) (i : Fin 3) :
      Continuous (fun U => leg U x μ v i) := by
    unfold leg
    split_ifs
    · exact continuous_const
    · exact continuous_apply _
    exact (continuous_apply _).mul (continuous_apply _)
  exact continuous_pi fun _ => (((hl _ _ _ _).mul (hl _ _ _ _)).mul (hl _ _ _ _)).mul (hl _ _ _ _)

end XuGap.Su2Construction.Block
end
