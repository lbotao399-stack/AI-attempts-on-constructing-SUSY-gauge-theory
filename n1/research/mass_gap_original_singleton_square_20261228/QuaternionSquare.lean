import XuGap.PartnerWord

/-!
# An identity for a single alternating quaternionic matrix

The left and right ordered choices give modulus squares. The
assignment factors on the other side still carry opposite phases.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X I : Type*} [Fintype I] [DecidableEq I] {N : ℕ}

theorem quaternion_square (o : I ≃ Fin N) (hn : 0 < N) {m : ℕ} (hm : m*2 = N)
    {A J : CBlock I} (hs : Aᵀ = -A) (hj : barBlock J = J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ J A)
    (p : X → ReplicaProbe I)
    (hp : ∀ x, partner J (p x).1 = (p x).2)
    (hq : ∀ x, partner J (p x).2 = -(p x).1)
    (l : List X) :
    ((slotChoices p l).map fun b => (Complex.normSq (singleValue o A b) : ℂ)).sum =
    ((divisions l).map (diagonalTerm o p A A)).sum := by
  have h := diagonal_eq_cross o hn (l.map p) A
  rw [diagonal_expand o hn hm p l A A hs hs,cross_expand o hn p (partner J) hp hq] at h
  simp_rw [mixed_norm o hn hm hs hj ho hd ha] at h
  exact h.symm

theorem quaternion_square_joint {o : I ≃ Fin N} (hn : 0 < N)
    {A : CBlock (I ⊕ I)} {J : CBlock I}
    (hs : Aᵀ = -A) (hj : barBlock (jointForm J J) = jointForm J J)
    (ho : Jᵀ * J = 1) (hd : J.det = 1) (ha : respectsJ (jointForm J J) A)
    (p : X → ReplicaProbe (I ⊕ I))
    (hp : ∀ x, partner (jointForm J J) (p x).1 = (p x).2)
    (hq : ∀ x, partner (jointForm J J) (p x).2 = -(p x).1) (l : List X) :
    ((slotChoices p l).map fun b => (Complex.normSq (singleValue (jointOrder o) A b) : ℂ)).sum =
    ((divisions l).map (diagonalTerm (jointOrder o) p A A)).sum :=
  quaternion_square (jointOrder o) (by omega) (show N*2 = N+N by omega)
    hs hj (joint_orthogonal ho) (joint_det_one hd) ha p hp hq l

end XuGap

#print axioms XuGap.quaternion_square
#print axioms XuGap.quaternion_square_joint
