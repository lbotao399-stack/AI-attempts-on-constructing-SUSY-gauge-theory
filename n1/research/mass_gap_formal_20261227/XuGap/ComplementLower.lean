import XuGap.ComplementBlocks
import XuGap.MajoranaMass

/-!
# Coercivity after removing complete spin blocks

For a vector supported on the complementary coordinates, its
charge transform has the same support. A kernel of the compressed
quadratic form would contradict the real-part lower bound on D.
-/

noncomputable section
open Matrix Equiv
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {I K P : Type*} [Fintype I] [Fintype K] [Fintype P] [DecidableEq I]
local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := I))

omit [DecidableEq I] in
theorem separatedRows_fill {e : (K ⊕ Paired P) ≃ I} {C : CBlock I}
    (hc : separatedRows e C) (w : Paired P → ℂ) (k : K) :
    (C *ᵥ fillComplement e w) (e (Sum.inl k)) = 0 := by
  rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
  unfold separatedRows at hc
  simp only [hc, fillComplement_left, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]

theorem restricted_orthogonal {e : (K ⊕ Paired P) ≃ I} {C : CBlock I}
    (hc : separatedRows e C) (A : CBlock I)
    {w : Paired P → ℂ} (hw : remainingBlock e A *ᵥ w = 0) :
    realForm ((EuclideanSpace.equiv I ℂ).symm (fillComplement e w)) (star C * A) = 0 := by
  rw [realForm, map_mul, ContinuousLinearMap.mul_apply, realForm_star_right,
    EuclideanSpace.inner_eq_star_dotProduct]
  suffices he : (A *ᵥ fillComplement e w) ⬝ᵥ star (C *ᵥ fillComplement e w) = 0 from
    congrArg Complex.re he
  rw [dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
  have hr (p : Paired P) : (A *ᵥ fillComplement e w) (e (Sum.inr p)) = 0 :=
    (fillComplement_mul e A w p).trans (congrFun hw p)
  simp only [hr, Pi.star_apply, separatedRows_fill hc, star_zero, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add]

theorem nearIdentity_positive {D : CBlock I} (hd : ‖D - 1‖ < 1) {v : SpinSpace I}
    (hv : v ≠ 0) : 0 < realForm v D := by
  have hb := realForm_lower v (D - 1) (le_refl _)
  rw [realForm_sub, realForm_one] at hb
  have hp := mul_lt_mul_of_pos_right hd (sq_pos_of_pos (norm_pos_iff.mpr hv))
  linarith

theorem remainingBlock_regular [DecidableEq P] {e : (K ⊕ Paired P) ≃ I} {C D : CBlock I}
    (hc : separatedRows e C) (hu : C ∈ unitary _) (hd : ‖D - 1‖ < 1) :
    (remainingBlock e (C * D)).det ≠ 0 := by
  intro h
  obtain ⟨w,hw,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have he := restricted_orthogonal hc _ hk
  rw [← mul_assoc, unitary.star_mul_self_of_mem hu, one_mul] at he
  have hv : (EuclideanSpace.equiv I ℂ).symm (fillComplement e w) ≠ 0 := by
    intro h0
    have hz : fillComplement e w = 0 := congrArg (EuclideanSpace.equiv I ℂ) h0
    apply hw
    funext p
    exact (fillComplement_right e w p).symm.trans (congrFun hz (e (Sum.inr p)))
  exact (nearIdentity_positive hd hv).ne he.symm

end XuGap

#print axioms XuGap.separatedRows_fill
#print axioms XuGap.restricted_orthogonal
#print axioms XuGap.nearIdentity_positive
#print axioms XuGap.remainingBlock_regular
