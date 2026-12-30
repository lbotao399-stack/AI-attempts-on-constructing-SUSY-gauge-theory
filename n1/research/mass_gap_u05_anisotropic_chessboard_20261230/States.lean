import StripBound.Reality

/-! Reflection positivity for an arbitrary finite superposition, before taking any quotient. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
structure Laws (S : Schwinger) (G : Points) (o : Ops) : Prop where
  pts : PointClauses S G o
  trans : TranslationClause G
  ref : ReflectionClauses S G o

structure Packet where
  n : ℕ
  weight : Fin n → ℂ
  words : Fin n → Word
  pos : ∀ i, Positive (words i)

def bracket (S : Schwinger) (o : Ops) (F K : Packet) :=
  ∑ i, ∑ j, conj (F.weight i) * K.weight j * pairing S o (F.words i) (K.words j)

def square (S : Schwinger) (o : Ops) (F : Packet) : ℝ := (bracket S o F F).re

theorem bracket_real (q : Laws S G o) (F K : Packet) :
    conj (bracket S o F K) = bracket S o K F := by
  simp only [bracket,map_sum,map_mul,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [← conjugate_pairing q.pts q.ref (F.pos _) (K.pos _),mul_comm (F.weight i)]

theorem square_pos (q : Laws S G o) (F : Packet) : 0 ≤ square S o F :=
  q.ref.positive _ F.weight F.words (fun i => bra o (F.words i)) F.pos
    (fun _ => (reflected_word o _ _).2 rfl)

theorem square_eq (q : Laws S G o) (F : Packet) :
    square S o F = ‖bracket S o F F‖ := by
  have h : ((square S o F : ℝ) : ℂ) = bracket S o F F :=
    Complex.conj_eq_iff_re.mp (bracket_real q F F)
  exact (Complex.norm_of_nonneg (square_pos q F)).symm.trans (congrArg norm h)

def Packet.combine (F K : Packet) (a b : ℂ) : Packet where
  n := F.n + K.n
  weight := Fin.append (fun i => a*F.weight i) (fun j => b*K.weight j)
  words := Fin.append F.words K.words
  pos := by
    intro i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact F.pos _
    | right i => rw [Fin.append_right]; exact K.pos _

theorem bracket_left (S : Schwinger) (o : Ops) (F K H : Packet) (a b : ℂ) :
    bracket S o (F.combine K a b) H =
      conj a * bracket S o F H + conj b * bracket S o K H := by
  simp only [bracket,Packet.combine,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    map_mul,Finset.mul_sum,mul_assoc]

theorem bracket_right (S : Schwinger) (o : Ops) (F K H : Packet) (a b : ℂ) :
    bracket S o H (F.combine K a b) =
      a * bracket S o H F + b * bracket S o H K := by
  simp only [bracket,Packet.combine,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Finset.mul_sum,mul_assoc,Finset.sum_add_distrib]
  simp only [mul_left_comm (conj _) a, mul_left_comm (conj _) b]

theorem schwarz (q : Laws S G o) (F K : Packet) :
    ‖bracket S o F K‖ ^ 2 ≤ square S o F * square S o K := by
  rw [square_eq q,square_eq q]
  apply BoundsSplit.schwarz (v := bracket S o K F)
  intro a b
  have e : star a*a*bracket S o F F + star a*b*bracket S o F K +
      star b*a*bracket S o K F + star b*b*bracket S o K K =
      bracket S o (F.combine K a b) (F.combine K a b) := by
    rw [bracket_left,bracket_right,bracket_right]
    simp only [RCLike.star_def]
    ring
  rw [e]
  exact ⟨square_pos q _,Complex.conj_eq_iff_im.mp (bracket_real q _ _)⟩

#print axioms StripBound.Laws
#print axioms StripBound.Packet
#print axioms StripBound.bracket
#print axioms StripBound.square
#print axioms StripBound.bracket_real
#print axioms StripBound.square_pos
#print axioms StripBound.square_eq
#print axioms StripBound.Packet.combine
#print axioms StripBound.bracket_left
#print axioms StripBound.bracket_right
#print axioms StripBound.schwarz

end StripBound
end
