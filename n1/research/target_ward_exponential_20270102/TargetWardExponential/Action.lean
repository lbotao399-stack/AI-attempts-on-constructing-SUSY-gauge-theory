import TargetWardExponential.Direction

/-! The infinitesimal Ward relation is required on subwords only. The exterior has no normalization, parity or invertibility requirement. -/

namespace TargetWardExponential
noncomputable section
open Finset TargetGradedClusters
open scoped ComplexConjugate
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable [Fintype J]
variable {L S : Finset J} {A : J → Table J} {u Z b : Table J}
omit [Fintype J] in
def Ward (L S : Finset J) (A : J → Table J) (b Z : Table J) :=
  Agree S (act p L A Z) (conv p b Z)

theorem translated (v : Marked p L A) (q : Disjoint L S) (z : u ∅ = 0)
    (h : Pure p u) (w : Ward p L S A b Z) :
    Ward p L S A (b - act p L A u) (changeBy p u Z) := by
  have f : (-u) ∅ = 0 := by simp [z]
  have g := even_neg p h
  have e : Agree S (act p L A (expTable p (-u)))
      (conv p (expTable p (-u)) (act p L A (-u))) :=
    fun _ t => exp_rule p f g (q.mono_right t)
  intro s t
  rw [changeBy,act_product p _ _ v (q.mono_right t),
    mul_agree p e (H:=Z) (K:=Z) (fun _ _ => rfl) s t,
    mul_agree p (F:=expTable p (-u)) (G:=expTable p (-u)) (fun _ _ => rfl) w s t,
    act_neg,conv_neg,neg_conv,conv_assoc,sub_conv,← conv_assoc p b,conv_swap p b _ (exp_even p g)]
  rw [conv_assoc,← conv_assoc p (act p L A u),
    conv_swap p (act p L A u) _ (exp_even p g),conv_assoc,Pi.sub_apply,Pi.neg_apply]
  abel

theorem cancel (v : Marked p L A) (q : Disjoint L S) (z : u ∅ = 0)
    (h : Pure p u) (w : Ward p L S A b Z) (a : Agree S (act p L A u) b) :
    Agree S (act p L A (changeBy p u Z)) 0 := by
  have g : Agree S (b - act p L A u) 0 :=
    fun s f => sub_eq_zero.mpr (a s f).symm
  intro s t
  rw [translated p v q z h w s t,mul_agree p g
    (H:=changeBy p u Z) (K:=changeBy p u Z) (fun _ _ => rfl) s t,zero_conv]

theorem band_number (v : Marked p L A) (q : Disjoint L S) (z : u ∅ = 0)
    (h : Pure p u) (w : Agree S (act p L A Z) 0) :
    Ward p L S A (-act p L A u) (changeBy p u Z) := by
  have k : Ward p L S A 0 Z := by unfold Ward; rw [zero_conv]; exact w
  simpa only [zero_sub] using translated p v q z h k

end
end TargetWardExponential

#print axioms TargetWardExponential.Ward
#print axioms TargetWardExponential.translated
#print axioms TargetWardExponential.cancel
#print axioms TargetWardExponential.band_number
