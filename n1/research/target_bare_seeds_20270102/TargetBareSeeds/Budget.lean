import TargetBareSeeds.Roster

/-! The multiplicity is absorbed once per slot. The exponent on torus separation does not depend on the number or direction of differences. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
variable {V W A B : Type}
def share (C : ℝ) (j : ℕ) (v : Word V) : ℝ :=
  (v.map fun e => C * price j e.2).prod

theorem share_cons (C : ℝ) (j : ℕ) (e : V × Test) (v : Word V) :
    share C j (e :: v) = C * price j e.2 * share C j v := by
  rw [share,List.map_cons,List.prod_cons]; rfl

theorem share_pos {C : ℝ} (h : 0 ≤ C) (j : ℕ) (v : Word V) :
    0 ≤ share C j v := by
  induction v with
  | nil => exact zero_le_one
  | cons e v ih =>
    rw [share_cons]
    exact mul_nonneg (mul_nonneg h (price_pos _ _)) ih

theorem aggregate (l : List A) (f : A → ℝ) (M : ℝ) (h : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ (l.length : ℝ) * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih (fun u hu => h u (List.mem_cons_of_mem _ hu))) (h a List.mem_cons_self)

theorem sum_scalar (s : List A) (f : A → ℝ) (z : ℝ) :
    (s.map (fun a => z * f a)).sum = z * (s.map f).sum := by
  induction s with
  | nil => simp
  | cons a s ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,mul_add]

theorem share_join (l : Word V) (s : List (Word V)) (C : ℝ) (j : ℕ) :
    ((prepend l s).map (share C j)).sum =
      (l.map (fun e => C * price j e.2)).sum * (s.map (share C j)).sum := by
  induction l with
  | nil => simp [prepend]
  | cons a l ih =>
    have e : prepend (a :: l) s = s.map (fun v => a :: v) ++ prepend l s := by
      rw [prepend,List.flatMap_cons]; rfl
    rw [e,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,add_mul]
    simp only [List.map_map,Function.comp_def,share_cons]
    rw [sum_scalar s (share C j)]

theorem share_order (S : W → List (Term V)) (A : Finset W)
    {C : ℝ} (hc : 0 ≤ C) (j : ℕ) (w : Word W) (ha : ∀ e ∈ w, e.1 ∈ A) :
    ((liftWord S w).map (share C j)).sum ≤
      share (copies S A * C) (j + depth S A) w := by
  induction w with
  | nil => simp [liftWord,dataOf,expand,share]
  | cons e w ih =>
    obtain ⟨r,f⟩ := e
    have hr : r ∈ A := ha _ List.mem_cons_self
    have htail := ih (fun t ht => ha _ (List.mem_cons_of_mem _ ht))
    have hsum : 0 ≤ ((liftWord S w).map (share C j)).sum :=
      List.sum_nonneg fun _ hz => by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
        exact share_pos hc j u
    rw [lift_cons,share_join,share_cons]
    refine mul_le_mul ?_ htail hsum (mul_nonneg (by positivity) (price_pos _ _))
    change _ ≤ copies S A * C * price (j+depth S A) f
    rw [actions,List.map_map,mul_assoc]
    refine (aggregate _ _ (C * price (j+depth S A) f) ?_).trans ?_
    · intro t ht
      exact mul_le_mul_of_nonneg_left (derivative_cost t.2 f j _ (in_depth S hr ht)) hc
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (in_copies S hr))
        (mul_nonneg hc (price_pos _ _))

end
end TargetBareSeeds

#print axioms TargetBareSeeds.share
#print axioms TargetBareSeeds.share_cons
#print axioms TargetBareSeeds.share_pos
#print axioms TargetBareSeeds.aggregate
#print axioms TargetBareSeeds.sum_scalar
#print axioms TargetBareSeeds.share_join
#print axioms TargetBareSeeds.share_order
