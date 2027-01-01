import SectorGap.ContactPoly
import LatticeGap.Checks.Color

/-!
# Three adjoint colors

The average over the identity and three half turns fixes every invariant
polynomial. It kills any triple in which a color occurs twice or more.
The projection acts on the original noncommutative polynomial algebra.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
namespace SectorGap.LocalOrder

def shade (c a : Fin 3) : ℂ := if a = c then 1 else -1

theorem half (c : Fin 3) (p : Factor) :
    turn (halfTurn c) (FreeAlgebra.ι ℂ p) = shade c p.2 • FreeAlgebra.ι ℂ p := by
  rw [turn,FreeAlgebra.lift_ι_apply,Finset.sum_eq_single p.2]
  · by_cases e : p.2 = c
    · subst c
      simp [adj_halfTurn,shade]
    simp [adj_halfTurn,shade,e]
  · intro b _ hb
    simp [adj_halfTurn,hb.symm]
  · simp

/-- The character of a monomial under a diagonal color rotation. -/
def char (c : Fin 3) (l : List Factor) : ℂ := (l.map fun p => shade c p.2).prod

theorem rotate (c : Fin 3) (l : List Factor) :
    turn (halfTurn c) (LatticeGap.word l) = char c l • LatticeGap.word l := by
  induction l with
  | nil => simp [LatticeGap.word,char]
  | cons p l ih =>
    have e : LatticeGap.word (p::l) = FreeAlgebra.ι ℂ p * LatticeGap.word l := rfl
    have d : char c (p::l) = shade c p.2 * char c l := rfl
    rw [e,d,map_mul,half,ih,smul_mul_assoc,mul_smul_comm,mul_smul]

def average : Raw →ₗ[ℂ] Raw :=
  (4 : ℂ)⁻¹ • (LinearMap.id + ∑ c : Fin 3, (turn (halfTurn c)).toLinearMap)

theorem invariant {k : ℕ} {P : Raw} (h : P ∈ polyDim k) : average P = P := by
  simp only [average,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.sum_apply,AlgHom.toLinearMap_apply,h.2,Fin.sum_univ_three]
  module

def multiplier (l : List Factor) : ℂ :=
  (4 : ℂ)⁻¹ * (1 + ∑ c : Fin 3, char c l)

theorem average_word (l : List Factor) :
    average (LatticeGap.word l) = multiplier l • LatticeGap.word l := by
  simp only [average,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,
    LinearMap.sum_apply,AlgHom.toLinearMap_apply,rotate,multiplier,mul_smul,
    add_smul,one_smul,Finset.sum_smul]

theorem three_signs (a b d : Fin 3) :
    (4 : ℂ)⁻¹ * (1 + ∑ c : Fin 3, shade c a * (shade c b * shade c d)) =
      if a ≠ b ∧ a ≠ d ∧ b ≠ d then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    norm_num [Fin.sum_univ_three,shade,Fin.ext_iff]

theorem select_three (p q r : Factor) :
    multiplier [p,q,r] =
      if p.2 ≠ q.2 ∧ p.2 ≠ r.2 ∧ q.2 ≠ r.2 then 1 else 0 := by
  simpa only [multiplier,char,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using three_signs p.2 q.2 r.2

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.half
#print axioms SectorGap.LocalOrder.rotate
#print axioms SectorGap.LocalOrder.invariant
#print axioms SectorGap.LocalOrder.average_word
#print axioms SectorGap.LocalOrder.three_signs
#print axioms SectorGap.LocalOrder.select_three
