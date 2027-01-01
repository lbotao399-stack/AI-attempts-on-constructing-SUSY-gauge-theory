import TargetBareSeeds.Inside
import TargetBareSeeds.Cost

/-! A finite set of input labels determines the undifferentiated roster, a maximum number of terms, and a maximum order. All three are independent of the word length. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
variable {V W A B : Type}
open Classical

def labels (S : W → List (Term V)) (A : Finset W) : Finset V :=
  A.biUnion fun r => ((S r).map Prod.fst).toFinset

def depth (S : W → List (Term V)) (A : Finset W) : ℕ :=
  A.sup fun r => (S r).toFinset.sup fun t => t.2.length

def copies (S : W → List (Term V)) (A : Finset W) : ℕ :=
  A.sup fun r => (S r).length

theorem in_labels (S : W → List (Term V)) {A : Finset W} {r : W}
    (hr : r ∈ A) {t : Term V} (ht : t ∈ S r) :
    t.1 ∈ labels S A :=
  Finset.mem_biUnion.mpr ⟨r,hr,List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)⟩

theorem in_depth (S : W → List (Term V)) {A : Finset W} {r : W}
    (hr : r ∈ A) {t : Term V} (ht : t ∈ S r) :
    t.2.length ≤ depth S A :=
  (Finset.le_sup (s := (S r).toFinset) (f := fun x => x.2.length)
    (List.mem_toFinset.mpr ht)).trans (Finset.le_sup (f := fun a =>
      (S a).toFinset.sup fun x => x.2.length) hr)

theorem in_copies (S : W → List (Term V)) {A : Finset W} {r : W} (hr : r ∈ A) :
    (S r).length ≤ copies S A := Finset.le_sup (f := fun a => (S a).length) hr

def liftWord (S : W → List (Term V)) (w : Word W) := expand (dataOf S w)

theorem lift_cons (S : W → List (Term V)) (r : W) (f : Test) (w : Word W) :
    liftWord S ((r,f) :: w) = prepend (actions (S r) f) (liftWord S w) := rfl

theorem lift_inside {S : W → List (Term V)} {w : Word W} {v : Word V}
    (h : v ∈ liftWord S w) : inside v w := by
  simpa only [body_data] using expansion_inside (dataOf S w) h

theorem lift_member (S : W → List (Term V)) {A : Finset W} {w : Word W} {v : Word V}
    (ha : ∀ e ∈ w, e.1 ∈ A) (hv : v ∈ liftWord S w) :
    ∀ e ∈ v, e.1 ∈ labels S A := by
  induction w generalizing v with
  | nil =>
    have h : v = [] := List.mem_singleton.mp hv
    simp [h]
  | cons e w ih =>
    obtain ⟨r,f⟩ := e
    rw [lift_cons,prepend,List.mem_flatMap] at hv
    obtain ⟨z,hz,h⟩ := hv
    obtain ⟨v',hv',rfl⟩ := List.mem_map.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    rw [List.forall_mem_cons]
    exact ⟨in_labels S (ha _ List.mem_cons_self) ht,
      ih (fun a ha' => ha _ (List.mem_cons_of_mem _ ha')) hv'⟩

end
end TargetBareSeeds

#print axioms TargetBareSeeds.labels
#print axioms TargetBareSeeds.depth
#print axioms TargetBareSeeds.copies
#print axioms TargetBareSeeds.in_labels
#print axioms TargetBareSeeds.in_depth
#print axioms TargetBareSeeds.in_copies
#print axioms TargetBareSeeds.liftWord
#print axioms TargetBareSeeds.lift_cons
#print axioms TargetBareSeeds.lift_inside
#print axioms TargetBareSeeds.lift_member
