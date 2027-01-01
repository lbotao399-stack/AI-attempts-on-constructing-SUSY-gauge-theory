import ExactContacts.Pairing
import LatticeCharacter.Labels

/-!
# Chiral change of a whole coefficient family

The quarter turn acts on the output polynomial, including each
possible derivative of the test. Every word coefficient keeps its norm.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeCharacter SectorGap.LocalOrder
namespace ExactContacts

theorem chiral_coeff (l : List Factor) (P : Raw) :
    coeffL l (rawQuarter P) = (l.map factorPhase).prod * coeffL l P := by
  induction P using by_words with
  | word u =>
    change coeffL l (rawQuarter (word u)) = _ * coeffL l (word u)
    rw [rawQuarter_word,map_smul,smul_eq_mul]
    change _ * coeff l (word u) = _ * coeff l (word u)
    rw [coeff_word]
    split_ifs with d
    · rw [d]
    · simp
  | add A B h k => simp only [map_add,h,k,mul_add]
  | smul c A h =>
    rw [map_smul,map_smul,map_smul,h,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem phase_norm (p : Factor) : ‖factorPhase p‖ = 1 := by
  rcases p with ⟨(_|⟨ds,α⟩),i⟩
  · exact norm_one
  simp only [factorPhase,letterPhase,spinPhase]
  split <;> simp

theorem chiral_norm (l : List Factor) (P : Raw) :
    ‖coeff l (rawQuarter P)‖ = ‖coeff l P‖ := by
  have h : ‖(l.map factorPhase).prod‖ = 1 := by
    induction l with
    | nil => simp
    | cons p l ih => rw [List.map_cons,List.prod_cons,norm_mul,phase_norm,ih,one_mul]
  change ‖coeffL l (rawQuarter P)‖ = ‖coeffL l P‖
  rw [chiral_coeff,norm_mul,h,one_mul]

variable {tr : Trajectory}

def rotate (R : Renormalization tr) : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap rawQuarter.toLinearMap).comp (R.ren i N)
  ren_dim i N k V h γ := rawQuarter_dim (R.ren_dim i N k V h γ)
  ren_bound k V h γ l ε he := by
    obtain ⟨C,b⟩ := R.ren_bound k V h γ l ε he
    refine ⟨C, fun i N => ?_⟩
    exact (chiral_norm l (R.ren i N V γ)).trans_le (b i N)

theorem rotate_row (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (rotate R).ren i N V γ = rawQuarter (R.ren i N V γ) := rfl

theorem eq_ren {R S : Renormalization tr}
    (e : ∀ i N V γ, R.ren i N V γ = S.ren i N V γ) : R = S := by
  have t : R.ren = S.ren := by
    funext i N
    apply LinearMap.ext
    intro V
    exact Finsupp.ext (e i N V)
  cases R; cases S
  cases t
  rfl

theorem rotate_four (R : Renormalization tr) :
    rotate (rotate (rotate (rotate R))) = R :=
  eq_ren fun i N V γ => rawQuarter_four (R.ren i N V γ)

end ExactContacts
