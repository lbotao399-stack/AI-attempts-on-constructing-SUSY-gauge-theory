import MixAcross
import MixGo
import MixLinear
import MixStart

/-!
# Induction on the fixed field word, with a possibly mixed moving word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem two_words (s : SYM T)
    (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    (m : List (T.L × Test)) (d : CompactWord (T := T) m) :
    ∀ l : List (T.L × Test), CompactWord (T := T) l → ∀ w : T.U.smooth,
      Cluster T (word T l) (word T m T.Ω) w F X := by
  induction m with
  | nil => exact fun l _ w => vacuum_start s (escape_norm h) _ _
  | cons a m ih =>
    intro l c w
    have u := ih (fun p hp => d p (List.mem_cons_of_mem _ hp))
    let v := word T m T.Ω
    let E := T.field (part T false a.1) a.2
    let O := T.field (part T true a.1) a.2
    have split : word T (a :: m) T.Ω = E v + O v := by
      change T.field a.1 a.2 v = _
      conv_lhs => rw [← parts T a.1]
      simp only [map_add,LinearMap.add_apply,E,O]
    rw [split]
    have sep := through s h (d a (List.mem_cons_self ..)) a.1 l c
    apply add_vec
    · refine adjoint_step ?_ (fun r => adj_field s _ _ r w) rfl (u l c _)
      filter_upwards [sep] with i p
      rw [shifted_apply s,shifted_apply s]
      exact congrArg (fun B : Module.End ℂ T.U.smooth => B v) p.1
    · refine adjoint_step ?_ (fun r => adj_field s _ _ r w) (mirrored s l)
        (u _ (mirror_compact c) _)
      filter_upwards [sep] with i p
      rw [shifted_apply s,shifted_apply s]
      exact congrArg (fun B : Module.End ℂ T.U.smooth => B v) p.2

#print axioms SpacetimeMixing.two_words
end SpacetimeMixing
