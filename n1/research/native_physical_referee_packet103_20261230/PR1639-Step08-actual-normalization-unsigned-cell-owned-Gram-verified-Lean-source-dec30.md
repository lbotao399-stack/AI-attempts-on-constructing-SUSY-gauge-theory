Exact pinned Lean4.32 strict trust-zero warningsAsError exit0, three standard-axiom reports. Finite rectangular row with actual 1/9 coefficient, spin matching and disjoint cell owner, exact Gram 1/81 product of color transports and zero off cell, entry bound if color product entries≤1. Actual `cellSite` geometry/transport ownership inclusion separately proved mathematically; this finite theorem not itself native actual Transport.blockGluino identification. Exact source/log hashes and content:
c9931f87cd5bcbe583e0f33f3b1ef3b6f75890880bf62fd9cf6e7e441bed579a  t06-uv20/donor/Step08UnsignedCellGram.lean
2aa3c13ac6f6ab0097c207280119405464d2b2a8d970e22352d7d61ca2f43282  t06-uv20/donor/Step08UnsignedCellGram.olean
3e55c5541c1f9c2e3b857b17790185681615b43787e46e1b4f54011823541790  t06-uv20/donor/step08-unsigned-cell-gram-replay.log
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic
namespace Paper
open Matrix
open scoped BigOperators
noncomputable section
variable {Cell Site : Type*} [Fintype Cell] [DecidableEq Cell]

/-- Literal 1/9 row, spin preserved, one unsigned color transport per owned site. -/
def ownedUnsignedRow (owner : Site → Cell) (T : Site → Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Cell × Fin 4 × Fin 3) (Site × Fin 4 × Fin 3) ℂ :=
  fun p q => if owner q.1=p.1 ∧ p.2.1=q.2.1 then (1/9:ℂ)*T q.1 p.2.2 q.2.2 else 0

/-- Exact physical Gram, not the old normalized 1/81 signed average. -/
theorem owned_unsigned_gram (owner : Site → Cell) (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (p q : Site × Fin 4 × Fin 3) :
    ((ownedUnsignedRow owner T)ᴴ * ownedUnsignedRow owner T) p q =
      if owner p.1=owner q.1 ∧ p.2.1=q.2.1 then
        (1/81:ℂ)*((T p.1)ᴴ * T q.1) p.2.2 q.2.2 else 0 := by
  classical
  rcases p with ⟨x,s,a⟩
  rcases q with ⟨y,t,b⟩
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, ownedUnsignedRow,
    Fintype.sum_prod_type]
  by_cases ho : owner x=owner y
  · by_cases hs : s=t
    · subst t
      simp only [ho, and_self, if_true, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (owner y)]
      · rw [Finset.sum_eq_single s]
        · simp only [and_self, if_true]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          norm_num
          ring
        · intro j _ hj
          simp [hj]
        · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · simp
    · simp only [ho, hs, and_false, if_false]
      apply Finset.sum_eq_zero
      intro c _
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro k _
      by_cases h : j=s
      · have h' : j≠t := by rw [h]; exact hs
        simp [h']
      · simp [h]
  · simp only [ho, false_and, if_false]
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : owner x=c
    · have h' : owner y≠c := by rw [← h]; exact Ne.symm ho
      simp [h']
    · simp [h]

theorem owned_unsigned_gram_off_cell (owner : Site → Cell)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ) (p q : Site × Fin 4 × Fin 3)
    (h : owner p.1 ≠ owner q.1) :
    ((ownedUnsignedRow owner T)ᴴ * ownedUnsignedRow owner T) p q = 0 := by
  simp [owned_unsigned_gram, h]

theorem owned_unsigned_gram_bound (owner : Site → Cell)
    (T : Site → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ x y a b, ‖((T x)ᴴ * T y) a b‖ ≤ 1) (p q : Site × Fin 4 × Fin 3) :
    ‖((ownedUnsignedRow owner T)ᴴ * ownedUnsignedRow owner T) p q‖ ≤ 1/81 := by
  rw [owned_unsigned_gram]
  split_ifs
  · rw [norm_mul]
    have hn : ‖(1/81 : ℂ)‖ = 1/81 := by norm_num [norm_div]
    rw [hn]
    nlinarith [h p.1 q.1 p.2.2 q.2.2]
  · norm_num

#print axioms owned_unsigned_gram_off_cell
#print axioms owned_unsigned_gram_bound
#print axioms owned_unsigned_gram
end
end Paper
'Paper.owned_unsigned_gram_off_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.owned_unsigned_gram_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.owned_unsigned_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
