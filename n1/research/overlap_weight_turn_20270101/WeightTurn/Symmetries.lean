import WeightTurn.Parts

/-! The simultaneous splittings respect the full operations in the one-map lemma, even for labels containing derivatives and multiple weights. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

def PureWeight (d : ℕ) (V : Label) := part d V = V

theorem homogeneous_part (d : ℕ) (V : Label) : PureWeight d (part d V) := by
  rw [PureWeight,part_part,if_pos rfl]

theorem PureWeight.mem {V : Label} {d : ℕ} (h : PureWeight d V) : V ∈ Label.dim d := by
  have e := fixed d V
  rwa [show part d V = V from h] at e

theorem PureWeight.phase {V : Label} {d : ℕ} (h : PureWeight d V) :
    PureWeight d (lQuarter V) := (phase_part _ _).trans (congrArg lQuarter h)

theorem PureWeight.rotate {V : Label} {d : ℕ} (h : PureWeight d V) (a b : Fin 4) :
    PureWeight d (lquarter a b V) :=
  (rotate_part _ _ _ _).trans (congrArg (lquarter a b) h)

theorem PureWeight.reflect {V : Label} {d : ℕ} (h : PureWeight d V) (a : Fin 4) :
    PureWeight d (lrefl a V) := (reflection_part _ _ _).trans (congrArg (lrefl a) h)

theorem PureWeight.character {V : Label} {d : ℕ} (h : PureWeight d V) :
    liftAll V = Complex.I^d • lQuarter V := by
  have e := grade_label d V
  rwa [show part d V = V from h] at e

theorem raw_parity (P : Raw) : par P = weightMap (-1) P := by
  induction P using FreeAlgebra.induction with
  | grade0 x => rw [AlgHom.commutes, AlgHom.commutes]
  | grade1 p =>
    rw [par_ι,on_letter]
    obtain ⟨⟨ds,b,c⟩|⟨ds,i⟩,f⟩ := p <;>
      norm_num [Letter.weight,pow_add,pow_mul,LatticeDag.Exchange.isGluino]
  | add _ _ a b => rw [map_add,map_add,a,b]
  | mul _ _ a b => rw [map_mul,map_mul,a,b]

theorem raw_grade_parity (d : ℕ) (P : Raw) :
    par (piece d P) = (-1:ℂ)^d • piece d P := by
  rw [raw_parity]
  induction mem_word P using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨w,rfl⟩ := hw
    rw [piece_word]
    split
    · next a => rw [on_word,a]
    · simp
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,smul_add]
  | smul c _ _ a => rw [map_smul,map_smul,a,smul_comm]

theorem PureWeight.parity {V : Label} {d : ℕ} (h : PureWeight d V) :
    lpar V = (-1:ℂ)^d • V := by
  obtain ⟨P,p⟩ := exists_raw V
  have e : V.val = classicalZero.mkQ (piece d P) :=
    (congrArg Subtype.val (show part d V = V from h).symm).trans (at_rep d p)
  apply Subtype.ext
  rw [lpar_mk _ _ e,raw_grade_parity,map_smul,Submodule.coe_smul,e]

end WeightTurn

#print axioms WeightTurn.homogeneous_part
#print axioms WeightTurn.PureWeight.mem
#print axioms WeightTurn.PureWeight.phase
#print axioms WeightTurn.PureWeight.rotate
#print axioms WeightTurn.PureWeight.reflect
#print axioms WeightTurn.PureWeight.character
#print axioms WeightTurn.raw_parity
#print axioms WeightTurn.raw_grade_parity
#print axioms WeightTurn.PureWeight.parity
