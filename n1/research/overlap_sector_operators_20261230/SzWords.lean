import SzTwist
import SzPair

/-!
# Exchange a moving word with each letter of the fixed ket
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem words_limit (s : Seed T) (a : Graded T)
    (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    (m : List (T.L × Test)) (d : CompactWord (T := T) m) :
    ∀ l : List (T.L × Test), CompactWord (T := T) l → ∀ w : T.U.smooth,
      Pair T (word T l) (word T m T.Ω) w (word T m (proj T (word T l T.Ω))) F X := by
  induction m with
  | nil => exact fun l _ w => start s (escape_norm h) _ _
  | cons u m ih =>
    intro l c w
    have t := ih (fun p hp => d p (List.mem_cons_of_mem _ hp))
    let v := word T m T.Ω
    let E := T.field (part T false u.1) u.2
    let O := T.field (part T true u.1) u.2
    have split (y : T.U.smooth) : word T (u :: m) y = E (word T m y) + O (word T m y) := by
      change T.field u.1 u.2 (word T m y) = _
      conv_lhs => rw [← parts T u.1]
      simp only [map_add,LinearMap.add_apply,E,O]
    have sep := pass_field a h (d u (List.mem_cons_self ..)) u.1 l c
    have at_word (i : ι) (k : List (T.L × Test)) :
        atPoint T (X i) (word T k) = translateWord T k (X i) :=
      LinearMap.ext (transport_shift s _ k)
    rw [split,split]
    apply add_pair
    · refine step ?_ (field_adj s _ _) (t l c _)
      filter_upwards [sep] with i p
      rw [at_word]
      exact congrArg (fun B : Module.End ℂ T.U.smooth => B v) p.1
    · have z := t _ (mirror_compact c)
      rw [mirror_projection s a c] at z
      refine step ?_ (field_adj s _ _) (z _)
      filter_upwards [sep] with i p
      rw [at_word,at_word]
      exact congrArg (fun B : Module.End ℂ T.U.smooth => B v) p.2

#print axioms SectorLimit.words_limit
end SectorLimit
