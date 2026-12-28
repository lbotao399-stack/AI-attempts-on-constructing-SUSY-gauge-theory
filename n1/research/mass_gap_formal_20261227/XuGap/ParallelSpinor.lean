import XuGap.OverlapInverse

/-!
# Parallel spinors are exact zeros of the half-overlap

At a gap of the Hermitian Wilson kernel the difference between the
kernel and its sign has a continuous coefficient times H² - I.
This avoids making any choice of eigenvectors.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem polarSign_difference {A : CBlock S} (ha : IsSelfAdjoint A)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 / 2 ≤ r ^ 2) :
    ∃ B : CBlock S, A - polarSign A = B * (A * A - 1) := by
  let f := fun t : ℝ => plateauSign t / (|t| + 1)
  have hd (t : ℝ) : |t| + 1 ≠ 0 := by positivity
  have hf : Continuous f :=
    plateauSign_continuous.div (continuous_abs.add continuous_const) hd
  refine ⟨cfc f A, ?_⟩
  have hm : A * A - 1 = cfc (fun t : ℝ => t * t - 1) A := by
    rw [cfc_sub (fun t : ℝ => t * t) (fun _ => 1) A
      (continuous_id.mul continuous_id).continuousOn continuousOn_const]
    change A * A - 1 = cfc (fun t : ℝ => id t * id t) A - cfc (fun _ : ℝ => (1 : ℝ)) A
    rw [cfc_mul (id : ℝ → ℝ) id A continuous_id.continuousOn continuous_id.continuousOn,
      cfc_id ℝ A ha, cfc_const_one ℝ A ha]
  rw [hm, ← cfc_mul f (fun t => t * t - 1) A hf.continuousOn
    ((continuous_id.mul continuous_id).sub continuous_const).continuousOn]
  nth_rw 1 [← cfc_id ℝ A ha]
  rw [polarSign, ← cfc_sub (id : ℝ → ℝ) plateauSign A continuous_id.continuousOn
    plateauSign_continuous.continuousOn]
  apply cfc_congr
  intro r hr
  change r - plateauSign r = plateauSign r / (|r| + 1) * (r * r - 1)
  rw [show r * r - 1 = (|r| + 1) * (|r| - 1) by nlinarith [sq_abs r],
    ← mul_assoc, div_mul_cancel₀ _ (hd r), mul_sub, plateauSign_times_abs (h hr), mul_one]

theorem polarSign_on_unit_square {A : CBlock S} (ha : IsSelfAdjoint A)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ A → 1 / 2 ≤ r ^ 2)
    (v : S → ℂ) (hv : A *ᵥ (A *ᵥ v) = v) : polarSign A *ᵥ v = A *ᵥ v := by
  obtain ⟨B,hB⟩ := polarSign_difference ha h
  have he := congrArg (fun M : CBlock S => M *ᵥ v) hB
  simp only [sub_mulVec, ← mulVec_mulVec, one_mulVec, hv, sub_self, mulVec_zero] at he
  exact (sub_eq_zero.mp he).symm

variable (F : SpinTransport S)

def SpinTransport.parallelSpinor (v : S → ℂ) : Prop := ∀ i, F.step i *ᵥ v = v

theorem SpinTransport.parallel_grade {v : S → ℂ} (hv : F.parallelSpinor v) :
    F.parallelSpinor (F.grade *ᵥ v) := by
  intro i
  rw [mulVec_mulVec, (F.step_grade i).eq, ← mulVec_mulVec, hv i]

theorem SpinTransport.parallel_direction {v : S → ℂ} (hv : F.parallelSpinor v)
    (i : Fin 4) : F.direction i *ᵥ v = 0 := by
  have hs : star (F.step i) *ᵥ v = v := by
    conv_lhs => rhs; rw [← hv i]
    rw [mulVec_mulVec, unitary.star_mul_self_of_mem (F.step_unitary i), one_mulVec]
  simp only [SpinTransport.direction, SpinTransport.second, SpinTransport.first, add_mulVec,
    sub_mulVec, one_mulVec, smul_mulVec_assoc, ← mulVec_mulVec, hv i, hs, sub_self,
    smul_zero, mulVec_zero, add_zero]
  module

theorem SpinTransport.parallel_wilson {v : S → ℂ} (hv : F.parallelSpinor v) :
    F.negativeWilson *ᵥ v = -v := by
  simp only [SpinTransport.negativeWilson, Fin.sum_univ_four, add_mulVec, neg_mulVec, one_mulVec,
    F.parallel_direction hv, add_zero]

theorem SpinTransport.parallel_kernel {v : S → ℂ} (hv : F.parallelSpinor v) :
    F.kernel *ᵥ v = -(F.grade *ᵥ v) := by
  rw [SpinTransport.kernel, ← mulVec_mulVec, F.parallel_wilson hv, mulVec_neg]

theorem SpinTransport.parallel_zero
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2)
    {v : S → ℂ} (hv : F.parallelSpinor v) : F.halfOverlap *ᵥ v = 0 := by
  have hu : F.kernel *ᵥ (F.kernel *ᵥ v) = v := by
    rw [F.parallel_kernel hv, mulVec_neg, F.parallel_kernel (F.parallel_grade hv),
      neg_neg, mulVec_mulVec, F.grade_square, one_mulVec]
  rw [SpinTransport.halfOverlap, smul_mulVec_assoc, add_mulVec, one_mulVec,
    SpinTransport.polarStep, ← mulVec_mulVec, polarSign_on_unit_square F.kernel_star h v hu,
    F.parallel_kernel hv, mulVec_neg, mulVec_mulVec, F.grade_square, one_mulVec,
    add_neg_cancel, smul_zero]

end XuGap

#print axioms XuGap.polarSign_difference
#print axioms XuGap.polarSign_on_unit_square
#print axioms XuGap.SpinTransport.parallel_grade
#print axioms XuGap.SpinTransport.parallel_direction
#print axioms XuGap.SpinTransport.parallel_wilson
#print axioms XuGap.SpinTransport.parallel_kernel
#print axioms XuGap.SpinTransport.parallel_zero
