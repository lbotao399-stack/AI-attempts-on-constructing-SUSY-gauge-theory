import ReadingFit.Down
import ColumnTwist.Erasure

/-! Identify spinor orders and phases with the original doubled weights. Any ordering with the prescribed counts has the same phase. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open LatticeGap (Factor wordWeight)
open LatticeCharacter (spinPhase)

def indices (a : Multi) : List (Fin 4) :=
  List.replicate (a 0) 0 ++ List.replicate (a 1) 1 ++
  List.replicate (a 2) 2 ++ List.replicate (a 3) 3

theorem length_indices (a : Multi) : (indices a).length = mass a := by
  simp [indices,mass,Fin.sum_univ_succ]

theorem count_indices (a : Multi) (μ : Fin 4) : (indices a).count μ = a μ := by
  fin_cases μ <;> simp [indices,List.count_replicate]

def atom (p : Atom) : Factor := (.gluino (indices p.1) p.2.1,p.2.2)

def phase (l : Word) := (l.map fun p => spinPhase p.2.1).prod

theorem word_weight (l : Word) : wordWeight (l.map atom) = weight l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [weight,List.map_cons,wordWeight,List.sum_cons] at *
    rw [ih]
    simp [atom,LatticeGap.Letter.weight,length_indices,degree]

theorem word_phase (l : Word) : ColumnTwist.chi (l.map atom) = phase l := by
  simp only [ColumnTwist.chi,phase,List.map_map]
  rfl

theorem phase_four (l : Word) : phase l ^ 4 = 1 := by
  rw [← word_phase,ColumnTwist.chi]
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,mul_pow,
      LatticeCharacter.factorPhase_four,ih,one_mul]

end ReadingFit

#print axioms ReadingFit.length_indices
#print axioms ReadingFit.count_indices
#print axioms ReadingFit.word_weight
#print axioms ReadingFit.word_phase
#print axioms ReadingFit.phase_four
