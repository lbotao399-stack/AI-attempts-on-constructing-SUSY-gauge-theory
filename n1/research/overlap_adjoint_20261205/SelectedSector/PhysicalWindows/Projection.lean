import WindowJets.Locality
import Guarded.Location

/-! Distance on the original positive fine links uses the projected initial site. Distinct directions and real color components at the same site may have distance zero. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

abbrev Coordinate (n : ℕ) := ActualFiniteSU2OverlapU01.Link n × Fin 3

def cell (l m : ℕ) [NeZero l] [NeZero m] (o : Index)
    (i : Coordinate (l*m)) : Site m := parent l m o (anchor i.1.1)

def distance (l m : ℕ) [NeZero l] [NeZero m] (o : Index) (i j : Coordinate (l*m)) : ℝ :=
  nativeSupDist (cell l m o i) (cell l m o j)

theorem geometry (l m : ℕ) [NeZero l] [NeZero m] (o : Index) :
    Geometry (distance l m o) := by
  refine ⟨fun i => ?_,fun i j => Nat.cast_nonneg _,fun i j => ?_,fun i j k => ?_⟩
  · simp only [distance,distance_self,Nat.cast_zero]
  · rw [distance,distance,distance_symm]
  unfold distance
  exact_mod_cast distance_add _ _ _

def encode (l m : ℕ) [NeZero l] [NeZero m] (o : Index) :
    Coordinate (l*m) ↪ Site m × (Site l × Fin 4) × Fin 3 where
  toFun i := (cell l m o i, (Guarded.location l m o i.1).2, i.2)
  inj' := by
    intro i j e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext ((Guarded.location l m o).injective (Prod.ext e.1 e.2.1)) e.2.2

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.Coordinate
#print axioms XuGap.PhysicalWindows.cell
#print axioms XuGap.PhysicalWindows.distance
#print axioms XuGap.PhysicalWindows.geometry
#print axioms XuGap.PhysicalWindows.encode
