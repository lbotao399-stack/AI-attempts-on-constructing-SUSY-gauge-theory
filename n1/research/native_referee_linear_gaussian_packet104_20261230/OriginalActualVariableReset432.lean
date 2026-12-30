import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Original U08 actual padded Weyl reset (15:33:22, 16:44:48).
   The complementary Weyl block is scaled by the same positive norm,
   not by the identity. This file proves the literal finite reset
   algebra and whole-coordinate squared norm, not analytic Return. -/
namespace OriginalActualVariableReset
open scoped BigOperators

abbrev Pair := ℂ × ℂ
abbrev Ambient := Pair × Pair

def pairSize (v : Pair) : ℝ := Complex.normSq v.1 + Complex.normSq v.2
def paired (a b : ℂ) (v : Pair) : Pair :=
  (a*v.1 - (starRingEnd ℂ) b*v.2, b*v.1 + (starRingEnd ℂ) a*v.2)
def scalarPair (c : ℂ) (v : Pair) : Pair := (c*v.1, c*v.2)
def rhoSq (a b : ℂ) : ℝ := Complex.normSq a + Complex.normSq b

theorem paired_norm (a b : ℂ) (v : Pair) :
    pairSize (paired a b v) = rhoSq a b * pairSize v := by
  rcases v with ⟨x,y⟩
  simp only [paired, pairSize, rhoSq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem scalar_norm (c : ℂ) (v : Pair) :
    pairSize (scalarPair c v) = Complex.normSq c * pairSize v := by
  simp only [scalarPair, pairSize, Complex.normSq_mul]
  ring

def adjointPaired (a b : ℂ) (v : Pair) := paired ((starRingEnd ℂ) a) (-b) v

theorem adjoint_paired (a b : ℂ) (v : Pair) :
    adjointPaired a b (paired a b v) = scalarPair (rhoSq a b : ℂ) v := by
  rcases v with ⟨x,y⟩
  apply Prod.ext <;> apply Complex.ext <;>
    simp only [adjointPaired, paired, scalarPair, rhoSq, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

def ambientSize (v : Ambient) : ℝ := pairSize v.1 + pairSize v.2
def actualReset (a b : ℂ) (r : ℝ) (v : Ambient) : Ambient :=
  (paired a b v.1, scalarPair (r : ℂ) v.2)
noncomputable def actualInverseReset (a b : ℂ) (r : ℝ) (v : Ambient) : Ambient :=
  (scalarPair ((r*r)⁻¹ : ℝ) (adjointPaired a b v.1), scalarPair (r⁻¹ : ℝ) v.2)

theorem ambient_reset_norm (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b = r*r) : ambientSize (actualReset a b r v) = (r*r)*ambientSize v := by
  simp only [ambientSize, actualReset, paired_norm, scalar_norm, Complex.normSq_ofReal, hr]
  ring

theorem ambient_inverse_reset_norm (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b = r*r) (hp : r ≠ 0) :
    ambientSize (actualInverseReset a b r v) = (r*r)⁻¹ * ambientSize v := by
  simp only [ambientSize, actualInverseReset, scalar_norm, adjointPaired, paired_norm,
    Complex.normSq_ofReal, rhoSq, Complex.normSq_conj, Complex.normSq_neg] at *
  rw [hr]
  field_simp

theorem inverse_reset_left (a b : ℂ) (r : ℝ) (v : Ambient)
    (hr : rhoSq a b = r*r) (hp : r ≠ 0) :
    actualInverseReset a b r (actualReset a b r v) = v := by
  simp only [actualInverseReset, actualReset, adjoint_paired, hr, scalarPair]
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hp
  have hcc : (r*r : ℝ) ≠ 0 := mul_ne_zero hp hp
  apply Prod.ext <;> apply Prod.ext <;>
    push_cast <;> field_simp

def countSize {I : Type*} [Fintype I] (v : I → Ambient) : ℝ :=
  ∑ i, ambientSize (v i)

theorem count_reset_norm {I : Type*} [Fintype I] (a b : ℂ) (r : ℝ)
    (v : I → Ambient) (hr : rhoSq a b = r*r) :
    countSize (fun i => actualReset a b r (v i)) = r*r*countSize v := by
  simp only [countSize, ambient_reset_norm a b r _ hr, Finset.mul_sum]

theorem count_inverse_reset_norm {I : Type*} [Fintype I] (a b : ℂ) (r : ℝ)
    (v : I → Ambient) (hr : rhoSq a b = r*r) (hp : r ≠ 0) :
    countSize (fun i => actualInverseReset a b r (v i)) = (r*r)⁻¹*countSize v := by
  simp only [countSize, ambient_inverse_reset_norm a b r _ hr hp, Finset.mul_sum]

#print axioms paired_norm
#print axioms scalar_norm
#print axioms adjoint_paired
#print axioms ambient_reset_norm
#print axioms ambient_inverse_reset_norm
#print axioms inverse_reset_left
#print axioms count_reset_norm
#print axioms count_inverse_reset_norm
end OriginalActualVariableReset
