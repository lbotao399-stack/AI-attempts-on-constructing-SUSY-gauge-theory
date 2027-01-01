import WeightTurn.Action

/-! The coefficient action of the dilation by two. The distinct eigenvalues are indexed by doubled dimensions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

def D := weightMap 2

theorem distinct {m n : ℕ} (a : (2:ℂ)^m = 2^n) : m = n := by
  have b : (2:ℝ)^m = 2^n := by exact_mod_cast a
  exact (pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective b

theorem coefficient (l : List Factor) (P : Raw) :
    coeffL l (D P) = (2:ℂ)^(wordWeight l) * coeffL l P := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [D,on_word,map_smul,smul_eq_mul]
    by_cases h : w = l
    · rw [h]
    · have z : coeffL l (word w) = 0 := (coeff_word l w).trans (if_neg h)
      rw [z,mul_zero,mul_zero]
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,map_add,a,b,map_add,mul_add]
  | smul _ _ _ a => rw [map_smul,map_smul,a,map_smul,smul_eq_mul,smul_eq_mul];ring

theorem spectral (m : ℕ) (P : Raw) :
    D (piece m P) = (2:ℂ)^m • piece m P := by
  apply ext_coeff
  intro l
  rw [coefficient,map_smul,smul_eq_mul,pick]
  split <;> simp_all

theorem sample (m : ℕ) (P : Raw) :
    piece m (D P) = (2:ℂ)^m • piece m P := by
  apply ext_coeff
  intro l
  rw [map_smul,smul_eq_mul,pick,pick,coefficient]
  split <;> simp_all

end WeightTurn

#print axioms WeightTurn.distinct
#print axioms WeightTurn.coefficient
#print axioms WeightTurn.spectral
#print axioms WeightTurn.sample
