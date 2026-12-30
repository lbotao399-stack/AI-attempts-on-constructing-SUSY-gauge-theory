import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive

open scoped InnerProductSpace
namespace DotD12Compressed

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The odd compressed operator vanishes: anticommutation with its
Hilbert adjoint forces the sum of two nonnegative squared norms to vanish. -/
theorem odd_zero (B : K →L[ℂ] K) (h : B * B.adjoint = -(B.adjoint * B)) :
    B = 0 := by
  ext v
  have hsum : B * B.adjoint + B.adjoint * B = 0 := by rw [h, neg_add_cancel]
  have heq := congrArg (fun T : K →L[ℂ] K => ⟪v, T v⟫_ℂ) hsum
  change ⟪v, B (B.adjoint v) + B.adjoint (B v)⟫_ℂ = _ at heq
  have h₁ : ⟪v, B (B.adjoint v)⟫_ℂ = ⟪B.adjoint v,B.adjoint v⟫_ℂ := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (B.adjoint.adjoint_inner_right v (B.adjoint v))
  have h₂ : ⟪v, B.adjoint (B v)⟫_ℂ = ⟪B v,B v⟫_ℂ :=
    B.adjoint_inner_right v (B v)
  rw [inner_add_right, h₁, h₂] at heq
  have hr := congrArg (RCLike.re (K := ℂ)) heq
  simp only [map_add, inner_self_eq_norm_sq, zero_apply,
    inner_zero_right, map_zero] at hr
  have hn : ‖B v‖ = 0 := by nlinarith [sq_nonneg ‖B.adjoint v‖]
  exact norm_eq_zero.1 hn

variable {I : Type*}

/-- Equation (9) from the spacelike average yields zero odd compression
and ordinary commutativity for the entire compressed word roster. -/
theorem graded_compressed_commutative
    (B : I → K →L[ℂ] K) (odd : I → Bool) (dual : I → I)
    (hdual : ∀ a, B (dual a) = (B a).adjoint)
    (hodd : ∀ a, odd (dual a) = odd a)
    (hgraded : ∀ a b, B a * B b = if odd a && odd b then -(B b * B a) else B b * B a) :
    (∀ a, odd a = true → B a = 0) ∧ (∀ a b, Commute (B a) (B b)) := by
  have hz : ∀ a, odd a = true → B a = 0 := by
    intro a ha
    apply odd_zero
    simpa only [hdual, hodd, ha, Bool.and_self, Bool.true_eq, if_true] using hgraded a (dual a)
  refine ⟨hz, ?_⟩
  intro a b
  by_cases ha : odd a = true
  · rw [hz a ha]
    exact Commute.zero_left _
  · have ha' : odd a = false := Bool.eq_false_of_not_eq_true ha
    show B a * B b = B b * B a
    simpa [ha'] using hgraded a b

end DotD12Compressed
#print axioms DotD12Compressed.odd_zero
#print axioms DotD12Compressed.graded_compressed_commutative
