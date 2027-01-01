import TargetBareDifferences.Relate

/-! Naturality of the split injection, projection and reading at finite depth. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open scoped ComplexConjugate
variable {M : Mat} {τ : SpinRead} {a b : Bare}

theorem moved_sample (g : Frame M) (o : Option Point) (h : related M τ a b) :
    related M τ (sample o a) (sample (o.map (M *ᵥ ·)) b) := by
  intro U V hv
  rw [sample_eval, sample_eval, h _ _ (fill_pull g hv o)]

theorem moved_part (g : Frame M) (w : Path) (h : related M τ a b) :
    related M τ (part w a) (part (rotatePath g w) b) := by
  cases w with
  | nil => exact moved_sample g none h
  | cons i w =>
    have r := moved_sample g (some (address (i :: w))) h
    rw [Option.map_some, ← move_address g] at r
    exact minus_rel r (moved_sample g none h)

theorem ink_real (w : Path) (U : Links) : conj (ink w U) = ink w U := by
  cases w <;> simp [ink, dye_real]

theorem ink_moved (g : Frame M) (w : Path) {U V : Links} (h : PulledBack M U V) :
    ink (rotatePath g w) U = ink w V := by
  cases w with
  | nil => rfl
  | cons i w =>
    change dye (U (flag (address (rotatePath g (i::w))) (rotateAxis g i))) =
      dye (V (flag (address (i::w)) i))
    rw [move_address g, dye_pull g h]

theorem moved_write (g : Frame M) (e : Compatible M τ) (w : Path) (h : related M τ a b) :
    related M τ (writePath w a) (writePath (rotatePath g w) b) := by
  intro U V hv
  rw [written, written, ink_moved g w hv, e.scalar _ (ink_real w V), h _ _ (middle_pull g hv)]

theorem moved_projection (g : Frame M) (e : Compatible M τ) : respects M τ projection := by
  intro a b h
  exact assembled_rel g fun w => moved_write g e w (moved_part g w h)

theorem moved_embed (g : Frame M) (k : ℕ) : respects M τ (embed k) := by
  intro a b h U V hv
  rw [embed, plug_read, plug_read]
  exact h _ _ (fetch_pull g hv _)

theorem moved_readBack (g : Frame M) (k : ℕ) : respects M τ (readBack k) := by
  intro a b h U V hv
  rw [readBack, plug_read, plug_read]
  exact h _ _ (deposit_pull g hv _)

theorem moved_shallow (g : Frame M) (k : ℕ) : respects M τ (shallow k) := by
  intro a b h U V hv
  rw [shallow, plug_read, plug_read]
  exact h _ _ (clear_pull g hv _)

theorem moved_prepare (g : Frame M) (e : Compatible M τ) (k : ℕ) :
    respects M τ (prepare k) := by
  intro a b h
  have j := moved_shallow g k h
  exact plus_rel (moved_write g e [] j) (moved_readBack g k (minus_rel h j))

end
end TargetBareDifferences

#print axioms TargetBareDifferences.moved_sample
#print axioms TargetBareDifferences.moved_part
#print axioms TargetBareDifferences.ink_real
#print axioms TargetBareDifferences.ink_moved
#print axioms TargetBareDifferences.moved_write
#print axioms TargetBareDifferences.moved_projection
#print axioms TargetBareDifferences.moved_embed
#print axioms TargetBareDifferences.moved_readBack
#print axioms TargetBareDifferences.moved_shallow
#print axioms TargetBareDifferences.moved_prepare
