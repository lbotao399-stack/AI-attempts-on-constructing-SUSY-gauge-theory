import TargetWardExponential.Action

/-! One unpaired derivative includes odd marked positions. No parity or normalization condition is imposed on the exterior Z. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
variable {L S : Finset J} {A : J → Table J} {u Z b : Table J}
theorem one_mark {i : J} {s : Finset J} (v : i ∉ s) (z : u ∅ = 0)
    (e : Pure p u) (Z : Table J) :
    mark p i (changeBy p u Z) s =
      -conv p (mark p i u) (changeBy p u Z) s +
       conv p (expTable p (-u)) (mark p i Z) s := by
  have h := even_neg p e
  have m : mark p i (-u) = -mark p i u := by funext; simp [mark]
  have r := chain_on p v (F:=-u) (by simp [z]) h
  have w : Agree s Z Z := fun _ _ => rfl
  rw [changeBy,product_rule p Z (exp_even p h) v,mul_agree p r w s (Subset.refl s),
    m,conv_neg,neg_conv,Pi.neg_apply,← conv_swap p (mark p i u) _ (exp_even p h),conv_assoc]

theorem null_change {i j : J} (q : i ∉ S) (r : j ∉ S)
    (z : u ∅ = 0) (e : Pure p u) (h : Agree S (mark p i Z) (mark p j Z)) :
    Agree S (mark p i (changeBy p u Z) - mark p j (changeBy p u Z))
      (conv p (mark p j u - mark p i u) (changeBy p u Z)) := by
  intro s v
  rw [Pi.sub_apply,one_mark p (fun a => q (v a)) z e,one_mark p (fun a => r (v a)) z e,
    right_agree p _ (G:=mark p i Z) (H:=mark p j Z) (fun t a => h t (a.trans v)),
    sub_conv,Pi.sub_apply]
  abel

end
end TargetWardExponential

#print axioms TargetWardExponential.one_mark
#print axioms TargetWardExponential.null_change
