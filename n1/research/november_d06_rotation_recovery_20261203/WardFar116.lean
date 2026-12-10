import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-! Supplementary finite algebra for D06 R116. The positive trace, native
compact Ward contact, signed comparison and tensor covariance are analytical
arguments in ward_far116.md, not formalized here. -/
namespace D06.R116Ward
open scoped BigOperators

theorem masked_weighted_square
    {ι : Type*} [DecidableEq ι] (M I : Finset ι)
    (w r x y : ι → ℝ) (c E : ℝ) (hM : M ⊆ I)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hr : ∀ i ∈ I, 0 ≤ r i)
    (hc : ∀ i ∈ M, c ≤ r i)
    (hE : ∑ i ∈ I, (w i * r i * ((x i)^2 + (y i)^2)) ≤ E) :
    c * (∑ i ∈ M, w i * ((x i)^2 + (y i)^2)) ≤ E := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ M, w i * r i * ((x i)^2 + (y i)^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hnon : 0 ≤ w i * ((x i)^2 + (y i)^2) :=
        mul_nonneg (hw i (hM hi)) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      calc
        c * (w i * ((x i)^2 + (y i)^2)) ≤
            r i * (w i * ((x i)^2 + (y i)^2)) :=
          mul_le_mul_of_nonneg_right (hc i hi) hnon
        _ = _ := by ring
    _ ≤ ∑ i ∈ I, w i * r i * ((x i)^2 + (y i)^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hM
        (fun i hi _ => mul_nonneg (mul_nonneg (hw i hi) (hr i hi))
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ ≤ E := hE

theorem four_term_reflected (a b c d : ℝ) :
    a*c-a*d-b*c+b*d=(a-b)*(c-d) := by ring

theorem temporal_centered_shift (q a : ℝ) (hq : q ≠ 0) :
    (a/q-q*a)/2 = ((1/q-q)/2)*a := by
  field_simp

theorem transverse_centered_shift (a b c s : ℝ) :
    ((c*a-s*b)-(c*a+s*b))/2 = -s*b ∧
    ((s*a+c*b)-(-s*a+c*b))/2 = s*a := by
  constructor <;> ring

theorem first_gap_account (σ ar ai yr yi : ℝ) :
    (σ*ar+yr)*(σ*ar-yr)+(σ*ai+yi)*(σ*ai-yi) =
    σ^2*(ar^2+ai^2)-(yr^2+yi^2) := by ring

theorem second_gap_account (σ yr yi zr zi : ℝ) :
    (σ*yr+zr)*(zr-σ*yr)+(σ*yi+zi)*(zi-σ*yi) =
    (zr^2+zi^2)-σ^2*(yr^2+yi^2) := by ring

theorem conserved_chain_nonzero (σ a : ℝ) (ha : a ≠ 0) :
    σ*a+(-σ*a)=0 ∧ σ*(-σ*a)+σ^2*a=0 ∧ a^2>0 := by
  refine ⟨by ring, by ring, sq_pos_of_ne_zero ha⟩

theorem derivative_zero (ar ai b1r b1i b2r b2i b3r b3i : ℝ) :
    (0:ℝ)*ar-0*b1i-0*b2i-0*b3i=0 ∧
    (0:ℝ)*ai+0*b1r+0*b2r+0*b3r=0 := by
  constructor <;> ring

theorem four_real_contraction
    (a b c d x y z t H K : ℝ)
    (ha : a^2 ≤ H^2) (hb : b^2 ≤ K^2) (hc : c^2 ≤ K^2) (hd : d^2 ≤ K^2) :
    (a*x+b*y+c*z+d*t)^2 ≤ (H^2+3*K^2)*(x^2+y^2+z^2+t^2) := by
  have hCS :
      (a*x+b*y+c*z+d*t)^2 ≤ (a^2+b^2+c^2+d^2)*(x^2+y^2+z^2+t^2) := by
    nlinarith [sq_nonneg (a*y-b*x), sq_nonneg (a*z-c*x),
      sq_nonneg (a*t-d*x), sq_nonneg (b*z-c*y), sq_nonneg (b*t-d*y),
      sq_nonneg (c*t-d*z)]
  exact hCS.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms masked_weighted_square
#print axioms four_term_reflected
#print axioms temporal_centered_shift
#print axioms transverse_centered_shift
#print axioms first_gap_account
#print axioms second_gap_account
#print axioms conserved_chain_nonzero
#print axioms derivative_zero
#print axioms four_real_contraction
end D06.R116Ward
