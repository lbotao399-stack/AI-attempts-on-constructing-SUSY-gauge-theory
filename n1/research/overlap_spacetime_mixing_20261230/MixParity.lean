import MixLocal
import GoT.Lib.Labels

/-!
# Parity on a compact word leaves its vacuum coefficient fixed
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

def mirror (T : Theory) (l : List (T.L × Test)) : List (T.L × Test) :=
  l.map fun a => (T.par a.1,a.2)

theorem mirror_compact {l : List (T.L × Test)} (h : CompactWord (T := T) l) :
    CompactWord (T := T) (mirror T l) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

theorem rotation (s : SYM T) (l : List (T.L × Test)) :
    lo T (-1) * word T l = word T (mirror T l) * lo T (-1) := by
  induction l with
  | nil => simp [mirror,word]
  | cons a l ih =>
    change lo T (-1) * (T.field a.1 a.2 * word T l) =
      T.field (T.par a.1) a.2 * word T (mirror T l) * lo T (-1)
    rw [← mul_assoc,par_field s,mul_assoc,ih,mul_assoc]

theorem mirrored (s : SYM T) (l : List (T.L × Test)) :
    ⟪(T.Ω : T.H),(word T (mirror T l) T.Ω : T.H)⟫_ℂ =
      ⟪(T.Ω : T.H),(word T l T.Ω : T.H)⟫_ℂ := by
  have h : lo T (-1) T.Ω = T.Ω := Subtype.ext (s.vacuum_lor _)
  have e := congrArg (fun A : Module.End ℂ T.U.smooth => A T.Ω) (rotation s l)
  simp only [Module.End.mul_apply,h] at e
  have k := (T.U.lor (-1)).inner_map_map (T.Ω : T.H) (word T l T.Ω)
  rw [s.vacuum_lor] at k
  rw [← e]
  exact k

#print axioms SpacetimeMixing.mirror
#print axioms SpacetimeMixing.mirror_compact
#print axioms SpacetimeMixing.rotation
#print axioms SpacetimeMixing.mirrored
end SpacetimeMixing
