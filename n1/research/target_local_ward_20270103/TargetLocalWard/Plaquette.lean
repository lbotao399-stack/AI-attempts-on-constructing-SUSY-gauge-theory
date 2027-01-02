import TargetLocalWard.Smooth
import TargetLocalWard.Cut
import TargetLocalWard.Cosine

/-! A four-link witness on an actual lifted patch. The profile is affine in its lower coordinates. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper
variable {N : ℕ+}
def tile (N : ℕ+) : Set (Edge N) :=
  {(0,0),(unitStep 0,1),(0,1),(unitStep 1,0)}

def tileTrace (U : GaugeField N) := deficit (plaquette U 0 0 1)

theorem tile_law (ρ : Chart N) : PatchLaw ρ (tile N) tileTrace := by
  apply of_invariant
  · intro g U
    rw [tileTrace,plaquette_gauge,class_function]
    rfl
  · intro U V h
    simp only [tileTrace,plaquette,zero_add]
    rw [h (0,0) (by simp [tile]),h (unitStep 0,1) (by simp [tile]),
      h (0,1) (by simp [tile]),h (unitStep 1,0) (by simp [tile])]

theorem tile_lift (hn : 1 < N.val) : Lifted (tile N) := by
  apply lift_interval 0 1 hn
  intro e he
  simp only [tile, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl|rfl|rfl|rfl <;> simp [unitStep]

theorem tile_smooth (N : ℕ+) : ContDiff ℝ 6 (readField (ordered N) tileTrace) :=
  (((smooth_link (0,0)).mul (smooth_link (0 + unitStep 0,1))).mul
    ((smooth_link (0,1)).mul (smooth_link (0 + unitStep 1,0))).inv).read

def ramp (N : ℕ+) : Line N := fun e => if e.2 = 1 then ((e.1 0).val : ℝ) else 0

theorem tile_axis (hn : 1 < N.val) (ρ : Chart N) (a : Fin 3) (t : ℝ) :
    readField ρ tileTrace (t • axis a (ramp N)) = 1 - Real.cos (1 * t) := by
  rw [← map_smul,readField,tileTrace,plaquette]
  simp only [ρ.on_axis]
  simp [ramp,unitStep, ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn,arc_zero,
    deficit_arc]

theorem affine_pair (hn : 1 < N.val) (a : Fin 3) :
    hess (readField (ordered N) tileTrace) (axis a (ramp N)) (axis a (ramp N)) = 1 := by
  simpa using cosine_direction ((tile_smooth N).of_le (by norm_num)).contDiffAt _ _
    (tile_axis hn (ordered N) a)

end
end TargetLocalWard

#print axioms TargetLocalWard.tile
#print axioms TargetLocalWard.tileTrace
#print axioms TargetLocalWard.tile_law
#print axioms TargetLocalWard.tile_lift
#print axioms TargetLocalWard.tile_smooth
#print axioms TargetLocalWard.ramp
#print axioms TargetLocalWard.tile_axis
#print axioms TargetLocalWard.affine_pair
