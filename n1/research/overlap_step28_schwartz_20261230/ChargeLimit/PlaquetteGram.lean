import ChargeLimit.PlaquetteForm
import ChargeLimit.HaarLinear

/-! The quadratic form of the integrated matrix is exactly the
normalized scalar mean of a sum of squares. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

def gram (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : Matrix (Square N) (Square N) ℝ :=
  Matrix.of fun p q => mean β c (entry p q)

lemma gram_apply (β : ℝ) (c : SU2 → ℝ) (p q : Square N) :
    gram N β c p q = mean β c (entry p q) := rfl

lemma hermitian (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : (gram N β c).IsHermitian := by
  apply Matrix.ext
  intro p q
  rw [conjTranspose_apply,star_trivial,gram_apply,gram_apply,entry_symm]

def action (v : Square N → ℝ) (p : Square N) (X : Retained N) :=
  ∑ q, entry p q X * v q

lemma action_cont (v : Square N → ℝ) (p : Square N) : Continuous (action v p) :=
  continuous_finsetSum _ fun q _ => (entry_cont p q).mul continuous_const

lemma action_expand (v : Square N → ℝ) (p : Square N) (X : Retained N) :
    action v p X = ∑ s, row p s X * vector v s X := by
  simp only [action,entry,vector,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma expand (v : Square N → ℝ) (X : Retained N) :
    ∑ p, v p * action v p X = power v X := by
  simp only [action_expand,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [sq,← mul_assoc,← Finset.sum_mul]
  rfl

lemma gram_vector (β : ℝ) (hc : IsCutoff c) (v : Square N → ℝ) (p : Square N) :
    (gram N β c *ᵥ v) p = mean β c (action v p) := by
  have he := mean_sum β hc (g:=fun q X => entry p q X * v q)
    (fun q => (entry_cont p q).mul continuous_const)
  simp only [mean_mul_right] at he
  exact he.symm

theorem quadratic (β : ℝ) (hc : IsCutoff c) (v : Square N → ℝ) :
    star v ⬝ᵥ (gram N β c *ᵥ v) = mean β c (power v) := by
  have he := mean_sum β hc (g:=fun p X => v p * action v p X)
    (fun p => continuous_const.mul (action_cont v p))
  simp only [expand,mean_mul] at he
  simp only [dotProduct,Pi.star_apply,star_trivial,gram_vector β hc]
  exact he.symm

end ChargeLimit.Plaquette
