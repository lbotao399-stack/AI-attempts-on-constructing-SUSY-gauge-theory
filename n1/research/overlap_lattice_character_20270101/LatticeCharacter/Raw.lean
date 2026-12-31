import LatticeDag.Symmetry

/-! Adapted from archive packet 121, OriginalLatticeChargeRawAdapter.UNREPLAYED.lean, by lbotao399-stack. The character acts on the original fields before quotienting by the equations. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
namespace LatticeCharacter

def spinPhase (a : Fin 4) : ℂ := if a.val < 2 then Complex.I else -Complex.I
def letterPhase : Letter → ℂ
  | .curv _ _ _ => 1
  | .gluino _ a => spinPhase a
def factorPhase (p : Factor) := letterPhase p.1

def rawQuarter : Raw →ₐ[ℂ] Raw :=
  FreeAlgebra.lift ℂ fun p => factorPhase p • FreeAlgebra.ι ℂ p

theorem rawQuarter_gen (p : Factor) :
    rawQuarter (FreeAlgebra.ι ℂ p) = factorPhase p • FreeAlgebra.ι ℂ p := by
  simp [rawQuarter]

theorem factorPhase_four (p : Factor) : factorPhase p ^ 4 = 1 := by
  obtain ⟨_ | ⟨ds,a⟩, b⟩ := p
  · simp [factorPhase,letterPhase]
  · simp only [factorPhase, letterPhase, spinPhase]
    split_ifs <;> rw [show (4:ℕ)=2*2 by decide,pow_mul] <;>
      simp [Complex.I_sq]

theorem rawQuarter_word (l : List Factor) :
    rawQuarter (word l) = (l.map factorPhase).prod • word l := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    simp only [word,List.map_cons,List.prod_cons,map_mul,rawQuarter_gen]
    rw [show rawQuarter ((l.map (FreeAlgebra.ι ℂ)).prod) =
      (l.map factorPhase).prod • ((l.map (FreeAlgebra.ι ℂ)).prod) from ih]
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]

theorem rawQuarter_four (P : Raw) :
    rawQuarter (rawQuarter (rawQuarter (rawQuarter P))) = P := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [rawQuarter_gen,map_smul,smul_smul]
    rw [show factorPhase p * factorPhase p * factorPhase p * factorPhase p =
      factorPhase p ^ 4 by ring,factorPhase_four,one_smul]
  | add P Q h h' => simp only [map_add,h,h']
  | mul P Q h h' => simp only [map_mul,h,h']

theorem turn_quarter (u : XuGap.ActualFiniteSU2OverlapU01.SU2) (P : Raw) :
    turn u (rawQuarter P) = rawQuarter (turn u P) := by
  induction P using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes]
  | grade1 p =>
    simp only [rawQuarter_gen,map_smul,turn_ι,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change factorPhase p • (_ • FreeAlgebra.ι ℂ (p.1,b)) =
      _ • (factorPhase (p.1,b) • FreeAlgebra.ι ℂ (p.1,b))
    rw [show factorPhase (p.1,b) = factorPhase p from rfl,smul_comm]
  | mul P Q h h' => simp only [map_mul,h,h']
  | add P Q h h' => simp only [map_add,h,h']

theorem rawQuarter_rawDim {n : ℕ} {P : Raw} (h : P ∈ rawDim n) :
    rawQuarter P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  | mem x hx =>
    obtain ⟨l,h0,hw,rfl⟩ := hx
    rw [rawQuarter_word]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l,h0,hw,rfl⟩)

theorem rawQuarter_dim {n : ℕ} {P : Raw} (h : P ∈ polyDim n) :
    rawQuarter P ∈ polyDim n :=
  ⟨rawQuarter_rawDim h.1,fun u => by rw [turn_quarter,h.2 u]⟩

end LatticeCharacter

#print axioms LatticeCharacter.rawQuarter_gen
#print axioms LatticeCharacter.factorPhase_four
#print axioms LatticeCharacter.rawQuarter_word
#print axioms LatticeCharacter.rawQuarter_four
#print axioms LatticeCharacter.turn_quarter
#print axioms LatticeCharacter.rawQuarter_rawDim
#print axioms LatticeCharacter.rawQuarter_dim
