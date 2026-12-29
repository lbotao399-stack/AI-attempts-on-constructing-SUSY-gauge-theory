import XuGap.Sprint19Gaussian
import XuGap.Sprint19SignedTransport

/-!
# Exact symmetric relative entropy

Both densities are on the same finite physical coordinates. The normalizers
cancel from the *difference of log likelihood expectations*, without a
determinant bound or a smallness restriction on covariance perturbations.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real Matrix ProbabilityTheory
open scoped Matrix

variable {I : Type*} [Fintype I]

def pairing (Q C : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, Q i j * C i j

theorem pairing_sub (Q R C D : Matrix I I ℝ) :
    pairing (Q - R) (C - D) =
      pairing Q C - pairing Q D - (pairing R C - pairing R D) := by
  simp only [pairing, Matrix.sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  abel

theorem jeff_expand (p q : ℝ) :
    jeff p q = (p * log p - p * log q) - (q * log p - q * log q) := by
  unfold jeff
  ring

theorem expand_form (Q : Matrix I I ℝ) (v : I → ℝ) :
    v ⬝ᵥ Q *ᵥ v = ∑ i, ∑ j, Q i j * (v i * v j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

namespace Chart

variable [DecidableEq I] (A P : Chart I) {a : ℝ}

theorem quadratic_projection (ha : 0 < a) (v c : I → ℝ) :
    Integrable (fun x => (v ⬝ᵥ (x - c)) ^ 2) (A.law a) ∧
    (∫ x, (v ⬝ᵥ (x - c)) ^ 2 ∂A.law a) =
      (v ⬝ᵥ A.C *ᵥ v) / a + (v ⬝ᵥ (A.m - c)) ^ 2 :=
  ⟨integrable_pow_of_mem_interior_integrableExpSet (A.projected_domain ha v c) 2,
   projected_second (A.projected_domain ha v c) _ _ (A.projected_mgf ha v c)⟩

theorem joint_moment (ha : 0 < a) (c : I → ℝ) (i j : I) :
    Integrable (fun x => (x - c) i * (x - c) j) (A.law a) ∧
    (∫ x, (x - c) i * (x - c) j ∂A.law a) =
      A.C i j / a + (A.m - c) i * (A.m - c) j := by
  obtain ⟨hi, ei⟩ := A.quadratic_projection ha (Pi.single i 1) c
  obtain ⟨hj, ej⟩ := A.quadratic_projection ha (Pi.single j 1) c
  obtain ⟨hs, es⟩ := A.quadratic_projection ha (Pi.single i 1 + Pi.single j 1) c
  simp only [add_dotProduct, mulVec_add, dotProduct_add, single_one_dotProduct,
    mulVec_single_one, Pi.add_apply, transpose_apply] at hi ei hj ej hs es
  have e : (fun x => (x - c) i * (x - c) j) =
      fun x => (((x - c) i + (x - c) j) ^ 2 - (x - c) i ^ 2 - (x - c) j ^ 2) / 2 := by
    funext x
    ring
  rw [e]
  refine ⟨((hs.sub hi).sub hj).div_const _, ?_⟩
  have hsi : Integrable (fun x => ((x - c) i + (x - c) j) ^ 2 - (x - c) i ^ 2)
      (A.law a) := hs.sub hi
  rw [integral_div, integral_sub hsi hj, integral_sub hs hi, ei, ej, es,
    show A.C j i = A.C i j from congrArg (fun M : Matrix I I ℝ => M i j) A.symm]
  ring

theorem expected_form (ha : 0 < a) (c : I → ℝ) (Q : Matrix I I ℝ) :
    Integrable (fun x => (x - c) ⬝ᵥ Q *ᵥ (x - c)) (A.law a) ∧
    (∫ x, (x - c) ⬝ᵥ Q *ᵥ (x - c) ∂A.law a) =
      pairing Q A.C / a + (A.m - c) ⬝ᵥ Q *ᵥ (A.m - c) := by
  have h (i j : I) : Integrable (fun x => Q i j * ((x - c) i * (x - c) j)) (A.law a) :=
    (A.joint_moment ha c i j).1.const_mul _
  have r (i : I) : Integrable (fun x => ∑ j, Q i j * ((x - c) i * (x - c) j)) (A.law a) :=
    integrable_finset_sum _ fun j _ => h i j
  simp_rw [expand_form]
  refine ⟨integrable_finset_sum _ fun i _ => r i, ?_⟩
  rw [integral_finset_sum _ (fun i _ => r i)]
  unfold pairing
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => h i j), Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, (A.joint_moment ha c i j).2]
  ring

theorem log_pdf (ha : 0 < a) (x : I → ℝ) :
    log (A.pdf a x) = -(a / 2) * ((x - A.m) ⬝ᵥ A.Q *ᵥ (x - A.m)) - log (A.mass a) := by
  unfold pdf weight
  rw [Real.log_div (exp_pos _).ne' (A.mass_pos ha).ne', log_exp]

theorem cross_log (ha : 0 < a) :
    Integrable (fun x => A.pdf a x * log (P.pdf a x)) ∧
    (∫ x, A.pdf a x * log (P.pdf a x)) =
      -(pairing P.Q A.C + a * ((A.m - P.m) ⬝ᵥ P.Q *ᵥ (A.m - P.m))) / 2 - log (P.mass a) := by
  obtain ⟨hi, ei⟩ := A.expected_form ha P.m P.Q
  have hconst : Integrable (fun _ => log (P.mass a)) (A.law a) := by
    rw [A.law_integrable ha]
    exact (A.pdf_integrable ha).mul_const _
  have c : (∫ _ : I → ℝ, log (P.mass a) ∂A.law a) = log (P.mass a) := by
    rw [A.law_integral ha, integral_mul_const, A.pdf_normalized ha, one_mul]
  rw [← A.law_integrable ha (fun x => log (P.pdf a x)),
    ← A.law_integral ha (fun x => log (P.pdf a x))]
  simp_rw [P.log_pdf ha]
  refine ⟨(hi.const_mul _).sub hconst, ?_⟩
  rw [integral_sub (hi.const_mul _) hconst, integral_const_mul, ei, c]
  field_simp
  ring

def divergence (a : ℝ) : ℝ :=
  (pairing (P.Q - A.Q) (A.C - P.C) +
    a * ((A.m - P.m) ⬝ᵥ P.Q *ᵥ (A.m - P.m) +
         (A.m - P.m) ⬝ᵥ A.Q *ᵥ (A.m - P.m))) / 2

theorem joint_entropy (ha : 0 < a) :
    Integrable (fun x => jeff (A.pdf a x) (P.pdf a x)) ∧
    (∫ x, jeff (A.pdf a x) (P.pdf a x)) = A.divergence P a := by
  obtain ⟨haa, eaa⟩ := A.cross_log A ha
  obtain ⟨hap, eap⟩ := A.cross_log P ha
  obtain ⟨hpa, epa⟩ := P.cross_log A ha
  obtain ⟨hpp, epp⟩ := P.cross_log P ha
  simp only [jeff_expand]
  refine ⟨(haa.sub hap).sub (hpa.sub hpp), ?_⟩
  have ha' : Integrable (fun x => A.pdf a x * log (A.pdf a x) -
      A.pdf a x * log (P.pdf a x)) := haa.sub hap
  have hp' : Integrable (fun x => P.pdf a x * log (A.pdf a x) -
      P.pdf a x * log (P.pdf a x)) := hpa.sub hpp
  rw [integral_sub ha' hp', integral_sub haa hap,
    integral_sub hpa hpp, eaa, eap, epa, epp, divergence, pairing_sub,
    show P.m - A.m = -(A.m - P.m) by abel, mulVec_neg, neg_dotProduct_neg]
  simp only [sub_self, zero_dotProduct]
  ring

end Chart
end XuGap.Sprint19

#print axioms XuGap.Sprint19.pairing_sub
#print axioms XuGap.Sprint19.jeff_expand
#print axioms XuGap.Sprint19.expand_form
#print axioms XuGap.Sprint19.Chart.quadratic_projection
#print axioms XuGap.Sprint19.Chart.joint_moment
#print axioms XuGap.Sprint19.Chart.expected_form
#print axioms XuGap.Sprint19.Chart.log_pdf
#print axioms XuGap.Sprint19.Chart.cross_log
#print axioms XuGap.Sprint19.Chart.joint_entropy
