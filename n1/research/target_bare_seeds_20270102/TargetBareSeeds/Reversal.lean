import TargetBareSeeds.Star
import TargetBareSeeds.Ordered

/-! A reflected expansion reverses the summation order. Only the finite sums are interchanged. The order of fields in every summand is fixed. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
open TargetReconstruction.Periodic

theorem lift_append {V W : Type} (S : W → List (Term V)) (w v : Word W) :
    liftWord S (w ++ v) = joinWords (liftWord S w) (liftWord S v) := by
  simp only [liftWord,dataOf,List.map_append,expand_append]

theorem lift_last {V W : Type} (S : W → List (Term V)) (w : Word W) (r : W)
    (f : Test) (T : Word V → ℂ) :
    ((liftWord S (w ++ [(r,f)])).map T).sum =
      ((liftWord S w).map fun u => ((actions (S r) f).map fun a => T (u ++ [a])).sum).sum := by
  rw [lift_append,join_sum]
  have e : liftWord S [] = [[]] := rfl
  simp only [lift_cons,prepend_sum,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem starred_cons (X : RawArray p N Z) (e : X.R × Test) (w : Word X.R) :
    starred X (e :: w) = starred X w ++ [conjugate X e] := by
  rw [starred,List.map_cons,List.reverse_cons]; rfl

theorem reversal (w : Word Y.R) (T : Word X.R → ℂ) :
    ((liftWord (duals h k) (starred Y w)).map T).sum =
      ((liftWord (terms h k) w).map fun v => T (starred X v)).sum := by
  induction w generalizing T with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨r,f⟩ := e
    rw [starred_cons, conjugate, lift_last, dual_lift, ih, lift_cons, prepend_sum]
    simp only [List.map_map,Function.comp_def,starred_cons]
    exact commute_sum _ _ (fun u a => T (starred X u ++ [conjugate X a]))

theorem comparison_limit (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : Tendsto (fun n => (N m n : ℝ)) atTop atTop) (hb : X.Bounded c β)
    (hu : Separate (p m) u ∧ InHalf (p m) u)
    (hw : Separate (p m) w ∧ InHalf (p m) w) :
    close (fun n => Y.value c β m n (starred Y u ++ w))
      (fun n => ((liftWord (terms h k) u).map fun i =>
        ((liftWord (terms h k) w).map fun j => X.value c β m n (starred X i ++ j)).sum).sum) := by
  have b := Approved.append h k (backward h k (starred Y u)) (forward h k w)
  have a := (move_word h k hc hp hN hb b
    (by rw [body_append,body_data,body_data]; exact across (hp m) hu hw)).2
  simp only [body_append,body_data,expand_append,join_sum] at a
  have e (S : Y.R → List (Term X.R)) (v : Word Y.R) :
      expand (dataOf S v) = liftWord S v := rfl
  simp_rw [e, reversal] at a
  exact a

end
end TargetBareSeeds

#print axioms TargetBareSeeds.lift_append
#print axioms TargetBareSeeds.lift_last
#print axioms TargetBareSeeds.starred_cons
#print axioms TargetBareSeeds.reversal
#print axioms TargetBareSeeds.comparison_limit
