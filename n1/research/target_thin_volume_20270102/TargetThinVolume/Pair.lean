import TargetCellBounds.Chessboard

/-! On the actual even torus put the observable at the origin, its time reflection across the adjacent link plane, and vacuum in all other cells. -/

namespace TargetThinVolume
noncomputable section
open TargetReconstruction.Cells TargetReconstruction.Cells.Board
open scoped BigOperators
variable {H : ℕ} [NeZero H] {X : Type} {tag : X → Bool}
  {turn : Fin 4 → X → X} {x y : X}
def kind (tag : X → Bool) (t : Bool) (x : X) : Prop := tag x = t

def reflected (H : ℕ) : Cell H := reduce H (flipCell 3 0)

theorem different (H : ℕ) [NeZero H] : (0 : Cell H) ≠ reflected H := by
  haveI : Fact (1 < 2*H) := ⟨by have := NeZero.ne H; omega⟩
  intro e
  have v := congrFun e 3
  simp [reflected,reduce,flipCell] at v

def pair (H : ℕ) [NeZero H] (turn : Fin 4 → X → X) (x y : X) (n : Index) : X :=
  if reduce H n = 0 then x else if reduce H n = reflected H then turn 3 x else y

theorem tiled (H : ℕ) [NeZero H] (tag : X → Bool) (turn : Fin 4 → X → X) (x y : X) :
    Tiling H (kind tag) (pair H turn x y) where
  per n q := by
    have e : reduce H (fun i => n i + 2 * H * q i) = reduce H n := by
      funext i
      have h := ZMod.natCast_self (2*H)
      push_cast at h
      simp only [reduce,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
        h,zero_mul,add_zero]
    simp only [pair,e]
  kind n := ⟨_,rfl⟩

end
end TargetThinVolume

#print axioms TargetThinVolume.kind
#print axioms TargetThinVolume.reflected
#print axioms TargetThinVolume.different
#print axioms TargetThinVolume.pair
#print axioms TargetThinVolume.tiled
