import LatticeCharacter.Raw

/-! Off-diagonal spin support flips the phase at every gamma matrix. The actual chiral bilinear has character minus one. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
open LatticeGap LatticeDag.Symmetry
open XuGap.ActualFiniteSU2OverlapU01
open scoped ComplexConjugate Matrix
namespace LatticeCharacter

theorem spin_sq (i : Fin 4) : spinPhase i * spinPhase i = -1 := by
  unfold spinPhase
  split_ifs <;> simp [Complex.I_mul_I]

theorem spin_bar (i : Fin 4) : (starRingEnd ℂ) (spinPhase i) = -spinPhase i := by
  unfold spinPhase
  split_ifs <;> simp

theorem gamma_flip (μ i j : Fin 4) :
    gammaSpin μ i j * spinPhase j = -spinPhase i * gammaSpin μ i j := by
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [gammaSpin,spinPhase]

theorem plus_support (i j : Fin 4) :
    let c := (chargeSpin * ((1 / 2 : ℂ) • (1 + gradingSpin))) i j
    c * (spinPhase i * spinPhase j) = -c := by
  have hc : chargeSpin = !![0,-1,0,0; 1,0,0,0; 0,0,0,1; 0,0,-1,0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [chargeSpin,spinJ,gradingSpin,Matrix.mul_apply,Fin.sum_univ_four]
  have e (a b : Fin 4) (h : chargeSpin a b ≠ 0) : spinPhase a = spinPhase b := by
    rw [hc] at h
    fin_cases a <;> fin_cases b <;> norm_num [spinPhase] at h ⊢
  have d (a b : Fin 4) (h : (1 + gradingSpin) a b ≠ 0) : a = b := by
    fin_cases a <;> fin_cases b <;> norm_num [gradingSpin,Matrix.one_apply] at h ⊢
  dsimp only
  rw [Matrix.mul_apply,Finset.sum_mul,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : chargeSpin i a = 0
  · rw [h,zero_mul,zero_mul,neg_zero]
  by_cases k : (1 + gradingSpin) a j = 0
  · rw [Matrix.smul_apply,k,smul_zero,mul_zero,zero_mul,neg_zero]
  rw [e i a h,d a j k,spin_sq,mul_neg_one]

end LatticeCharacter

#print axioms LatticeCharacter.spin_sq
#print axioms LatticeCharacter.spin_bar
#print axioms LatticeCharacter.gamma_flip
#print axioms LatticeCharacter.plus_support
