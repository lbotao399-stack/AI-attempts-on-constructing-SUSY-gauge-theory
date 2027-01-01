import WeightTurn.Invert
import WeightTurn.Block

/-! Inversion equals the axial rotation times i to the doubled dimension, with no restriction on the number of spinors. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

theorem single (p : Factor) :
    inversion (FreeAlgebra.ι ℂ p) =
    Complex.I ^ p.1.weight • rawQuarter (FreeAlgebra.ι ℂ p) := by
  obtain ⟨⟨ds,a,b⟩ | ⟨ds,i⟩, c⟩ := p
  · rw [curvature,rawQuarter_gen]
    simp only [Letter.weight,pow_add,pow_mul,Complex.I_sq,factorPhase,letterPhase,one_smul]
    norm_num [show Complex.I ^ 4 = 1 by norm_num [show (4:ℕ) = 2+2 by decide, pow_add, Complex.I_sq]]
  · have h := spinor ds i c
    apply smul_right_injective Raw Complex.I_ne_zero
    dsimp only
    rw [h, smul_smul]
    congr 1
    simp only [Letter.weight,pow_add,pow_mul,Complex.I_sq]
    rw [← mul_assoc, ← pow_succ',show 3+1 = 2*2 by decide,pow_mul,Complex.I_sq]
    norm_num

theorem entire (l : List Factor) :
    inversion (word l) = Complex.I ^ wordWeight l • rawQuarter (word l) := by
  induction l with
  | nil => simp [word_nil,wordWeight]
  | cons p l ih =>
    rw [word_cons,map_mul,map_mul,single,ih,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [wordWeight,List.map_cons,List.sum_cons,pow_add]

theorem grade (m : ℕ) (P : Raw) :
    inversion (piece m P) = Complex.I ^ m • rawQuarter (piece m P) := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [piece_word]
    split
    · next h => rw [entire,h]
    · simp
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,map_add,smul_add]
  | smul c _ _ a => rw [map_smul,map_smul,a,map_smul,smul_comm]

end WeightTurn

#print axioms WeightTurn.single
#print axioms WeightTurn.entire
#print axioms WeightTurn.grade
