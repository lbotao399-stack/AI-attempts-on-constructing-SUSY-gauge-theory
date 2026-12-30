import MassLift.Regions
import MassLift.Bilinear

/-! Turn word linearity into the two slot identities without permuting any letters. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function XuGap.CommonOS
variable {L : Type} [AddCommGroup L] [Module ℂ L] {k : ℕ}

theorem split_at {A : Type*} (v : Fin k → A) (j : Fin k) :
    ∃ u w : List A, ∀ x, List.ofFn (update v j x) = u ++ x :: w := by
  induction k with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨[],List.ofFn (fun i : Fin n => v i.succ),fun x => by
        rw [List.ofFn_succ]
        simp⟩
    · obtain ⟨u,w,h⟩ := ih (fun i => v i.succ) i
      refine ⟨v 0 :: u,w,fun x => ?_⟩
      have eq : (fun a : Fin n => update v i.succ x a.succ) =
          update (fun a : Fin n => v a.succ) i x := by
        funext a
        by_cases e : a = i
        · subst a; simp
        · simp [update_of_ne, e]
      rw [List.ofFn_succ, eq, h, update_of_ne (Fin.succ_ne_zero i).symm]
      rfl

def wordArray (F : ℕ → ℕ → List (L × XuGap.CommonOS.Probe) → ℂ) : ArrayOf L :=
  fun i N _ V f => F i N (List.ofFn fun j => (V j, f j))

theorem paired_update {A B : Type*} (v : Fin k → A) (f : Fin k → B) (a : Fin k) :
    ∃ u w : List (A × B),
      (∀ x, List.ofFn (fun j => (update v a x j, f j)) = u ++ (x, f a) :: w) ∧
      (∀ y, List.ofFn (fun j => (v j, update f a y j)) = u ++ (v a, y) :: w) := by
  obtain ⟨u,w,h⟩ := split_at (fun j => (v j, f j)) a
  refine ⟨u,w,fun x => ?_,fun y => ?_⟩
  · rw [← h (x, f a)]
    congr 1
    funext j
    by_cases e : j = a
    · subst j; simp
    · simp [e]
  · rw [← h (v a, y)]
    congr 1
    funext j
    by_cases e : j = a
    · subst j; simp
    · simp [e]

theorem separate_word (F : ℕ → ℕ → List (L × XuGap.CommonOS.Probe) → ℂ)
    (hl : ∀ i N u w (V W : L) (c : ℂ) f, F i N (u ++ (c • V + W,f) :: w) =
      c * F i N (u ++ (V,f) :: w) + F i N (u ++ (W,f) :: w))
    (ht : ∀ i N u w (V : L) (c : ℂ) (f g : XuGap.CommonOS.Probe),
      F i N (u ++ (V,c • f + g) :: w) =
      c * F i N (u ++ (V,f) :: w) + F i N (u ++ (V,g) :: w)) :
    Separate (wordArray F) := by
  constructor
  · intro i N m f
    constructor
    · intro v j a b
      obtain ⟨u,w,h,-⟩ := paired_update v f j
      simp only [wordArray, h]
      exact map_add (linearize (fun z => F i N (u ++ (z,f j) :: w))
        (fun x y c => hl i N u w x y c (f j))) a b
    · intro v j c a
      obtain ⟨u,w,h,-⟩ := paired_update v f j
      simp only [wordArray, h]
      exact map_smul (linearize (fun z => F i N (u ++ (z,f j) :: w))
        (fun x y d => hl i N u w x y d (f j))) c a
  · intro i N m v f j g
    obtain ⟨u,w,-,h⟩ := paired_update v f j
    have e := h (f j)
    rw [update_eq_self] at e
    simp only [wordArray, h, e]
    exact (map_sub (linearize (fun z => F i N (u ++ (v j,z) :: w))
      (fun p q c => ht i N u w (v j) c p q)) (f j) g).symm

#print axioms MassLift.split_at
#print axioms MassLift.wordArray
#print axioms MassLift.paired_update
#print axioms MassLift.separate_word

end MassLift
end
