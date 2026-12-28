import XuGap.OriginalSquare

/-!
# Mixed marks commute before any choice of basis
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} {N : ℕ}

theorem markMixed_commute (u v : ReplicaProbe I) (F : ReplicaTest I) :
    markMixed u (markMixed v F) = markMixed v (markMixed u F) := by
  funext A
  simp only [markMixed,wedgeStep]
  rw [add_right_comm A (exteriorPair (repL u.1) (repR u.2))]
  ring

theorem mixed_permutation (o : I ≃ Fin N) {a b : List (ReplicaProbe I)} (h : a.Perm b) :
    markSeries o markMixed a = markSeries o markMixed b := by
  unfold markSeries
  induction h with
  | nil => rfl
  | cons x _ ih => rw [List.foldr_cons,List.foldr_cons,ih]
  | swap x y l => exact markMixed_commute y x _
  | trans _ _ h k => exact h.trans k

variable [Fintype I] [DecidableEq I]

theorem norm_permutation (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    {A J : CBlock I} (hs : Aᵀ = -A) (hj : barBlock J = J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ J A)
    {a b : List (I → ℂ)} (h : a.Perm b) :
    (Complex.normSq (singleValue o A a) : ℂ) =
      (Complex.normSq (singleValue o A b) : ℂ) := by
  rw [← mixed_norm o hn hm hs hj ho hd ha,← mixed_norm o hn hm hs hj ho hd ha,
    mixed_permutation o (h.map (markWith (partner J)))]

theorem joint_norm_permutation (o : I ≃ Fin N) (hn : 0 < N)
    {A : CBlock (I ⊕ I)} {J : CBlock I} (hs : Aᵀ = -A)
    (hj : barBlock (jointForm J J) = jointForm J J) (ho : Jᵀ * J = 1)
    (hd : J.det = 1) (ha : respectsJ (jointForm J J) A)
    {a b : List (I ⊕ I → ℂ)} (h : a.Perm b) :
    (Complex.normSq (singleValue (jointOrder o) A a) : ℂ) =
      (Complex.normSq (singleValue (jointOrder o) A b) : ℂ) :=
  norm_permutation _ (by omega) (show N*2 = N+N by omega) hs hj
    (joint_orthogonal ho) (joint_det_one hd) ha h

end XuGap

#print axioms XuGap.markMixed_commute
#print axioms XuGap.mixed_permutation
#print axioms XuGap.norm_permutation
#print axioms XuGap.joint_norm_permutation
