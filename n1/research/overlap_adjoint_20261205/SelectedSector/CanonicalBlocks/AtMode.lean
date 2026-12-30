import CanonicalBlocks.Survivors
import CanonicalBlocks.Group

/-! The mode-local orientation list is a stable filtering of the supplied raw word. Reconstruct the full signed labels before appending the suffix. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
variable {F : Type} [DecidableEq F] (i : F) (w : List (F × Bool))

def bits := (here i w).map Prod.snd

theorem here_iff (t : F × Bool) : t ∈ here i w ↔ t ∈ w ∧ t.1 = i := by
  simp [here]

theorem away_iff (t : F × Bool) : t ∈ away i w ↔ t ∈ w ∧ t.1 ≠ i := by
  simp [away]

theorem bits_map : (bits i w).map (Prod.mk i) = here i w := by
  rw [bits,List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro t ht
  have e := ((here_iff i w t).mp ht).2
  simp only [Function.comp_apply,← e,id_eq]

theorem bits_length : (bits i w).length + (away i w).length = w.length := by
  have e := (List.filter_append_perm (fun t : F × Bool => decide (t.1 = i)) w).length_eq
  rw [List.length_append] at e
  rw [bits,List.length_map]
  exact e

theorem mode_kept {t : ℂ × List (F × Bool)} (ht : t ∈ terms i (normal (bits i w))) :
    t.2 <+: here i w ∧ t.2.Nodup ∧ t.2.length % 2 = (bits i w).length % 2 := by
  have e := first_orientations i (bits i w) ht
  rw [bits_map] at e
  exact e

variable {S : Type} [DecidableEq S] {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)

include K in
theorem grouped_action :
    action c j w = sign i w • modeOp c j i (normal (bits i w)) (action c j (away i w)) := by
  have eq : rawOps c j (here i w) = modeOp c j i (normal (bits i w)) := by
    rw [← normal_op K,rawOps]
    have h := congrArg (List.map j) (bits_map i w)
    rw [List.map_map] at h
    rw [← h]
    rfl
  change rawOps c j w 1 = _
  rw [group_mode K i w,eq,LinearMap.smul_apply,Module.End.mul_apply]
  rfl

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.bits
#print axioms XuGap.CanonicalBlocks.here_iff
#print axioms XuGap.CanonicalBlocks.away_iff
#print axioms XuGap.CanonicalBlocks.bits_map
#print axioms XuGap.CanonicalBlocks.bits_length
#print axioms XuGap.CanonicalBlocks.mode_kept
#print axioms XuGap.CanonicalBlocks.grouped_action
