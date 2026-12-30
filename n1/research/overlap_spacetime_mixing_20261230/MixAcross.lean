import MixSplit
import MixSpace
import MixParity
import MixTranslate

/-!
# Move a translated word across a fixed field without reversing its order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open GoT.Deriv

theorem through (s : SYM T)
    (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    {g : Test} (b : HasCompactSupport g) (W : T.L) (l : List (T.L × Test))
    (c : CompactWord (T := T) l) :
    ∀ᶠ i in F,
      (translateWord T l (X i) * T.field (part T false W) g =
       T.field (part T false W) g * translateWord T l (X i)) ∧
      (translateWord T l (X i) * T.field (part T true W) g =
       T.field (part T true W) g * translateWord T (mirror T l) (X i)) := by
  induction l with
  | nil => simp [mirror,translateWord]
  | cons a l ih =>
    have u := ih (fun p hp => c p (List.mem_cons_of_mem _ hp))
    filter_upwards [u,separate h a.2 g (c a (List.mem_cons_self ..)) b] with i hi d
    have t (p : T.L × Test) (m : List (T.L × Test)) :
        translateWord T (p :: m) (X i) =
          T.field p.1 (tr (X i) p.2) * translateWord T m (X i) := rfl
    rw [show mirror T (a :: l) = (T.par a.1, a.2) :: mirror T l from rfl,t,t]
    constructor
    · rw [mul_assoc,hi.1,← mul_assoc,swap_even s (even_part T W) _ d,mul_assoc]
    · rw [mul_assoc,hi.2,← mul_assoc,swap_odd s (odd_part T W) _ d,mul_assoc]

#print axioms SpacetimeMixing.through
end SpacetimeMixing
