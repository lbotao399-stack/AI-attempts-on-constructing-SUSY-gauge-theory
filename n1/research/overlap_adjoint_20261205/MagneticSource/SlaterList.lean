import CarEstimate

/-!
# Multilinearity and Pauli exclusion for a list of literal creation columns
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
variable {m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem filled_add (l r : List (Fields n)) (u v : Fields n) :
    filled (l++(u+v)::r) = filled (l++u::r) + filled (l++v::r) := by
  induction l with
  | nil => exact insert_add _ _ _
  | cons t l ih =>
    simp only [List.cons_append,filled,ih,map_add]

theorem filled_scale (l r : List (Fields n)) (c : ℂ) (v : Fields n) :
    filled (l++(c • v)::r) = c • filled (l++v::r) := by
  induction l with
  | nil => exact insert_scale _ _ _
  | cons t l ih =>
    simp only [List.cons_append,filled,ih,map_smul]

theorem filled_duplicate (l : List (Fields n)) (v : Fields n) (p : v ∈ l) :
    insertField v (filled l) = 0 := by
  induction l with
  | nil => simp at p
  | cons w l ih =>
    rw [filled]
    rcases List.mem_cons.mp p with rfl|e
    · exact insert_square _ _
    have h := insert_car v w (filled l)
    rwa [ih e,map_zero,add_zero] at h

theorem filled_nodup (l : List (Fields n)) (p : ¬l.Nodup) : filled l = 0 := by
  induction l with
  | nil => simp at p
  | cons v l ih =>
    by_cases e : v ∈ l
    · exact filled_duplicate _ _ e
    rw [filled,ih (fun h => p (List.nodup_cons.mpr ⟨e,h⟩)),map_zero]

theorem split_update [DecidableEq (Fin m)] (v : Fin m → V) (i : Fin m) (R : V →ₗ[ℂ] Fields n) :
    ∃ l r, ∀ x, List.ofFn (fun j => R (Function.update v i x j)) = l++R x::r := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (List.mem_finRange i)
  have d := List.nodup_finRange m
  rw [e,List.nodup_append] at d
  have p : i ∉ l := fun h => d.2.2 h List.mem_cons_self
  have q := (List.nodup_cons.mp d.2.1).1
  have a (x : V) (t : List (Fin m)) (h : i ∉ t) :
      t.map (fun j => R (Function.update v i x j)) = t.map (fun j => R (v j)) := by
    apply List.map_congr_left
    intro j hj
    have ne : j ≠ i := fun eq => h (eq ▸ hj)
    rw [Function.update_of_ne ne]
  refine ⟨l.map (fun j => R (v j)),r.map (fun j => R (v j)),?_⟩
  intro x
  have b (u : Fin m → Fields n) : List.ofFn u = (List.finRange m).map u := by
    rw [show List.finRange m = List.ofFn (fun j : Fin m => j) from rfl,List.map_ofFn]
    rfl
  rw [b,e,List.map_append,List.map_cons,a x l p,a x r q,Function.update_self]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.filled_add
#print axioms XuGap.MagneticGrid.filled_scale
#print axioms XuGap.MagneticGrid.filled_duplicate
#print axioms XuGap.MagneticGrid.filled_nodup
#print axioms XuGap.MagneticGrid.split_update
