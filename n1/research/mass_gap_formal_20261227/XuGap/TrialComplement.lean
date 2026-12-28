import XuGap.QuartetReference

/-!
# Use one estimate orthogonal to the four sampled columns

This supplies both the minus estimate and the upper bound on
the number of zero modes. The index is an output.
-/

noncomputable section
open Matrix Module
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}
    {A : trialMap n} {C κ s ε q : ℝ}
local notation "opB" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

structure trialComplement (D : CBlock (FullSlot n)) (A : trialMap n) (C : ℝ) : Prop where
  positive : 0 < C
  plus : ∀ z, opB (spinGrade n) (A z) = A z
  estimate : ∀ v, (∀ z, ⟪A z,v⟫_ℂ = 0) → ‖v‖ ≤ C * ‖opB D v‖

theorem trialComplement.minus (a : trialComplement D A C) : minusFloor D C := by
  refine ⟨a.positive.le,?_⟩
  intro v hv
  apply a.estimate
  intro z
  have hh := ContinuousLinearMap.adjoint_inner_right (opB (spinGrade n)) (A z) v
  rw [← ContinuousLinearMap.star_eq_adjoint,← map_star,spinGrade_star,hv,a.plus,
    inner_neg_right] at hh
  linear_combination (-1/2) * hh

theorem trialComplement.at_most (a : trialComplement D A C) :
    finrank ℂ (LinearMap.ker D.mulVecLin) ≤ 4 := by
  let e := EuclideanSpace.equiv (FullSlot n) ℂ
  let T := (LinearMap.adjoint A).comp
    (e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.ker D.mulVecLin).subtype)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    let w := e.symm (v : FullSlot n → ℂ)
    have hz : opB D w = 0 := congrArg e.symm v.property
    have hu : LinearMap.adjoint A w = 0 := hv
    have he := a.estimate w (fun z => by
      rw [← LinearMap.adjoint_inner_right,hu,inner_zero_right])
    rw [hz,norm_zero,mul_zero] at he
    exact Subtype.ext (congrArg e (norm_eq_zero.mp (le_antisymm he (norm_nonneg _))))
  simpa [SpinSpace] using LinearMap.finrank_le_finrank_of_injective hi

theorem trialComplement.reference (a : trialComplement D A C)
    (t : fourTrials D A s ε) (h : chargedOverlap D) (hn : Even n)
    (hs : (1+2*C)*ε < s) {I : Type} {B : I → Finset (BoxSite n)}
    (hq : ∀ i z, ‖windowRead (B i) (A z)‖ ≤ q * ‖z‖)
    (hk : 0 ≤ κ) (hm : q + (1+2*C)*ε ≤ κ * (s-(1+2*C)*ε)) :
    quartetReference D B C κ (C⁻¹^(6*n^4)) := by
  have m := a.minus
  obtain ⟨K,k⟩ := plusKernel_exists (m.pure h)
  exact ⟨h,m,t.pure m h hs a.at_most,t.reads m h hs a.at_most hq hk hm,
    K,k,m.pf_floor k h hn a.positive⟩

end XuGap

#print axioms XuGap.trialComplement.minus
#print axioms XuGap.trialComplement.at_most
#print axioms XuGap.trialComplement.reference
