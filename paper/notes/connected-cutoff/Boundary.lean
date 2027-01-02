import Raw
import YM.CF.Sedge.Craft

/-! # Boundary equations on two occupied lines

Both boundary identities use the spectral projections themselves. They
require neither a common rank nor a nonzero overlap of the lines. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n] {J P Q : Op n}

def boundary (J P : Op n) (v : n → ℂ) : FC n :=
  erasers (J *ᵥ v) + raw J (J *ᵥ P *ᵥ v)

theorem square_neg (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) : J * J = -1 := by
  rw [hs,neg_mul] at ho
  exact neg_eq_iff_eq_neg.mp ho

theorem boundary_split (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (R : Op n) (v : n → ℂ) :
    boundary J R v = erasers (J *ᵥ (1-R) *ᵥ v) - creators (R *ᵥ v) := by
  rw [boundary,raw_apply,mulVec_mulVec (R *ᵥ v) J J,square_neg hs ho,
    neg_mulVec,one_mulVec,map_neg,sub_mulVec,one_mulVec,mulVec_sub,map_sub]
  abel

theorem boundary_mixed (hs : Jᵀ = -J) (ho : Jᵀ * J = 1) (R : Op n) (v w : n → ℂ) :
    antiB (boundary J R v) (raw J w) = (v ⬝ᵥ w) • 1 := by
  rw [boundary,show ∀ a b c : FC n, antiB (a+b) c = antiB a c + antiB b c from by
    intro a b c; unfold antiB; rw [add_mul,mul_add]; abel, raw_anti hs,add_zero,raw_mixed ho]

theorem erasers_eq (v : n → ℂ) :
    erasers v = remove (WithLp.toLp 2 (star v)) := by
  rw [remove_def]
  simp [erasers]

private lemma to_ket (A : Op n) (v : n → ℂ) :
    acts A (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) := rfl

private lemma to_dual (hP : IsStarProjection P) (v : n → ℂ) :
    acts P (WithLp.toLp 2 (star v)) = WithLp.toLp 2 (star (Pᵀ *ᵥ v)) := by
  rw [to_ket,mulVec_transpose,star_vecMul,← star_eq_conjTranspose,hP.isSelfAdjoint]

theorem boundary_ket (hs : Jᵀ = -J) (ho : Jᵀ * J = 1)
    (hP : IsStarProjection P) (hc : Pᵀ * J = J * P)
    {ψ : Wave n} (hψ : acts (lineOp P) ψ = ψ) (v : n → ℂ) :
    acts (boundary J P v) ψ = 0 := by
  rw [boundary_split hs ho,act_sub,erasers_eq]
  have e : acts P (WithLp.toLp 2 (star (J *ᵥ (1-P) *ᵥ v))) = 0 := by
    rw [to_dual hP,mulVec_mulVec _ Pᵀ J,hc,mulVec_mulVec,mul_assoc,
      mul_sub,mul_one,hP.isIdempotentElem.eq,sub_self,mul_zero,zero_mulVec,star_zero]
    rfl
  have d : acts P (WithLp.toLp 2 (P *ᵥ v)) = WithLp.toLp 2 (P *ᵥ v) := by
    rw [to_ket,mulVec_mulVec,hP.isIdempotentElem.eq]
  rw [tars hP hψ e,show creators (P *ᵥ v) = create (WithLp.toLp 2 (P *ᵥ v)) from rfl,
    tarp hP hψ d,sub_zero]

theorem boundary_bra (hs : Jᵀ = -J) (ho : Jᵀ * J = 1)
    (hQ : IsStarProjection Q) (hc : Qᵀ * J = J * Q)
    {Ω : Wave n} (hΩ : acts (lineOp Q) Ω = Ω) (v : n → ℂ) :
    acts (star (boundary J (1-Q) v)) Ω = 0 := by
  rw [boundary_split hs ho,sub_sub_cancel,star_sub,act_sub,erasers_eq,remove,star_star]
  have e : acts Q (WithLp.toLp 2 (star (J *ᵥ Q *ᵥ v))) =
      WithLp.toLp 2 (star (J *ᵥ Q *ᵥ v)) := by
    rw [to_dual hQ,mulVec_mulVec _ Qᵀ J,hc,mulVec_mulVec _ (J * Q) Q,mul_assoc,
      hQ.isIdempotentElem.eq,mulVec_mulVec]
  have d : acts Q (WithLp.toLp 2 ((1-Q) *ᵥ v)) = 0 := by
    rw [to_ket,mulVec_mulVec,mul_sub,mul_one,hQ.isIdempotentElem.eq,sub_self,zero_mulVec]
    rfl
  rw [tarp hQ hΩ e,show star (creators ((1-Q) *ᵥ v)) =
    remove (WithLp.toLp 2 ((1-Q) *ᵥ v)) from rfl,tars hQ hΩ d,sub_zero]

end
end Paper.Occupied
