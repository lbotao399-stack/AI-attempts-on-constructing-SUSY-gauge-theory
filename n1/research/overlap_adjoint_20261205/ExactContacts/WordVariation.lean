import ExactContacts.CauchyWord

/-!
# Uniform signed variation with no inverse singular value
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

variable {A B : Kernel N} (e : Even N) (s : Skew A) (u : Skew B) (f : Rows N k)
include e s u

set_option maxHeartbeats 500000 in
theorem word_interval {x y : ℝ} (q : x ≤ y)
    (b : ∀ t ∈ Set.Icc x y, ‖A + (t:ℂ) • B‖ ≤ 1) :
    ‖orderedWord N k (A+(y:ℂ) • B) f - orderedWord N k (A+(x:ℂ) • B) f‖ ≤
      Real.exp 1 * (∏ i, len (f i)) * (↑((N-k)/2 : ℕ) * ‖B‖) * (y-x) := by
  let F := fun z : ℂ => orderedWord N k (A + z • B) f
  have h (t : ℝ) : HasDerivAt (fun r : ℝ => F r) (deriv F (t:ℂ)) t :=
    ((line_entire A B f) (t:ℂ)).hasDerivAt.comp_ofReal
  rw [←Real.norm_of_nonneg (sub_nonneg.mpr q)]
  change ‖F y - F x‖ ≤ _
  exact (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le (f:=fun u : ℝ => F u)
    (fun r _ => (h r).differentiableAt)
    (fun t p => by rw [(h t).deriv]; exact word_slope s u f e (b t p))
    (Set.left_mem_Icc.mpr q) (Set.right_mem_Icc.mpr q)

theorem word_change (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) :
    ‖orderedWord N k B f - orderedWord N k A f‖ ≤
      Real.exp 1 * (∏ i, len (f i)) * (↑((N-k)/2 : ℕ) * ‖B-A‖) := by
  have d : Skew (B-A) := by
    intro i j
    rw [Matrix.sub_apply,Matrix.sub_apply,u i j,s i j,neg_sub_neg,neg_sub]
  have h (t : ℝ) (p : t ∈ Set.Icc (0:ℝ) 1) : ‖A + (t:ℂ) • (B-A)‖ ≤ 1 := by
    have eq : A + (t:ℂ) • (B-A) = ((1-t:ℝ):ℂ) • A + (t:ℂ) • B := by
      push_cast
      module
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Complex.norm_of_nonneg p.1,Complex.norm_of_nonneg (sub_nonneg.mpr p.2)]
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr p.2),
      mul_le_mul_of_nonneg_left b p.1]
  simpa only [Complex.ofReal_one,Complex.ofReal_zero,one_smul,zero_smul,add_zero,
    add_sub_cancel,add_sub_cancel_left,add_sub_cancel_right,add_comm A (B-A),sub_add_cancel,
    sub_zero,mul_one] using word_interval e s d f zero_le_one h

end ExactContacts.Majorana
