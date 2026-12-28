import XuGap.RotatedResponse

/-!
# Binary assignments retaining the order and multiplicity of labels
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X I : Type*} {N : ℕ}

abbrev Division (X : Type*) := List X × List X

def putFirst (x : X) (d : Division X) : Division X := (x::d.1,d.2)
def putSecond (x : X) (d : Division X) : Division X := (d.1,x::d.2)

def divisions : List X → List (Division X)
  | [] => [([],[])]
  | x :: l => (divisions l).map (putFirst x) ++ (divisions l).map (putSecond x)

theorem divisions_num (l : List X) : (divisions l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [divisions,List.length_append,List.length_map,List.length_map,
      ih,List.length_cons,pow_succ,mul_two]

def probeRows (p : X → ReplicaProbe I) : List X → TestWord I
  | [] => blankWord _
  | x :: l => (probeRows p l).attach (p x).1 (p x).2

def probeValue (o : I ≃ Fin N) (p : X → ReplicaProbe I)
    (c : ℂ) (A : CBlock I) (l : List X) :=
  c^l.length * slotWord o A (probeRows p l).rows

def diagonalTerm (o : I ≃ Fin N) (p : X → ReplicaProbe I)
    (A E : CBlock I) (d : Division X) :=
  probeValue o p (-Complex.I) A d.1 * probeValue o p Complex.I E d.2

variable [Fintype I] [DecidableEq I]

theorem probeValue_insert (o : I ≃ Fin N) (hn : 0 < N) (p : X → ReplicaProbe I)
    (c : ℂ) (A : CBlock I) (x : X) (l : List X) :
    probeValue o p c A (x::l) = c * (probeValue o p c (A + exteriorPair (p x).1 (p x).2) l -
      probeValue o p c A l) := by
  have he := exterior_affine o hn A (probeRows p l).rows (p x).1 (p x).2 1
  rw [one_smul,one_mul] at he
  simp only [probeValue,probeRows,TestWord.attach,List.length_cons,he,pow_succ]
  ring

theorem diagonalTerm_step (o : I ≃ Fin N) (hn : 0 < N) (p : X → ReplicaProbe I)
    (A E : CBlock I) (x : X) (d : Division X) :
    let K := exteriorPair (p x).1 (p x).2
    diagonalTerm o p A E (putFirst x d) + diagonalTerm o p A E (putSecond x d) =
      -Complex.I * (diagonalTerm o p (A+K) E d - diagonalTerm o p A (E+K) d) := by
  simp only [diagonalTerm,putFirst,putSecond,probeValue_insert o hn]
  ring

end XuGap

#print axioms XuGap.divisions_num
#print axioms XuGap.probeValue_insert
#print axioms XuGap.diagonalTerm_step
