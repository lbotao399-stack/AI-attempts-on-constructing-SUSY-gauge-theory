import StripBound.LinearCombination

/-! The exact chessboard leaf of the pinned lattice graph. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
theorem operator {S : Schwinger} {o : Ops} (a : ∀ V, Estimate S o V) :
    OperatorBound S o := by
  intro V
  obtain ⟨N,C,J,_,b⟩ := a V
  refine ⟨N,C,J,?_⟩
  intro ε h k f hf ht n m c d F F' E K K' E' H L
  have x : F' = fun i => bra o (F i) :=
    funext fun i => (reflected_word _ _ _).mp (H i).2.1
  have y : K' = fun j => bra o (K j) :=
    funext fun j => (reflected_word _ _ _).mp (L j).2.1
  have z : E = fun i => bra o (slide 0 ε (F i)) := by
    funext i
    obtain ⟨u,hu,r⟩ := (H i).2.2
    exact ((reflected_word _ _ _).mp r).trans (congrArg (bra o) ((moved_time _ _ _).mp hu))
  have v : E' = fun j => slide 0 ε (K j) :=
    funext fun j => (moved_time _ _ _).mp (L j).2.2
  rw [x,y,z,v]
  exact b ε f ⟨h,hf,ht⟩ k ⟨n,c,F,fun i => (H i).1⟩ ⟨m,d,K,fun j => (L j).1⟩

theorem chessboard (P : Programme) (E : Euclid P) : Chessboard P E := by
  intro z D h seam adj pts tr refl many σ
  have e : Inputs P.R z D := ⟨h,seam,many⟩
  exact operator (all_fields e (σ := σ) ⟨pts σ,tr σ,refl σ⟩ (adj σ))

/-- A closed proposition with the original leaf as its literal body. -/
def Claim : Prop := ∀ (P : Programme) (E : Euclid P), LatticeDag.FieldNodes.Chessboard P E

theorem verified : Claim := chessboard

#print axioms StripBound.operator
#print axioms StripBound.chessboard
#print axioms StripBound.Claim
#print axioms StripBound.verified

end StripBound
end
