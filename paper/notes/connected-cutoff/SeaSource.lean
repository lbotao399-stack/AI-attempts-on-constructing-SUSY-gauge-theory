import Boundary
import RightCAR

/-! # The Gaussian kernel on a pair of occupied lines

The same odd operator is moved from the bra through the whole word. At
the ket the change of boundary is exactly the column of J(P + Q - 1).
No nonsingularity condition is imposed on that skew matrix. -/
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n] {J P Q : Op n}

def reading (Ω ψ : Wave n) : FC n →ₗ[ℂ] ℂ where
  toFun A := inner ℂ Ω (acts A ψ)
  map_add' A B := by rw [act_add,inner_add_right]
  map_smul' c A := by rw [act_smul,inner_smul_right]; rfl

theorem slope_vector {M : Op n} (h : Mᵀ = -M) (p : n) :
    slopeForm M p = ExteriorAlgebra.ι ℂ (M *ᵥ Pi.single p 1) := by
  rw [slopeForm,vector_gen,mulVec_single_one,Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : M p q = -M q p := congrArg (fun A : Op n => A q p) h
  rw [smul_smul,e,show (1/2 : ℂ) * (M q p - - M q p) = M q p by ring]
  rfl

theorem kernel_skew (hs : Jᵀ = -J) (hp : Pᵀ * J = J * P) (hq : Qᵀ * J = J * Q) :
    (J * (P - (1-Q)))ᵀ = -(J * (P - (1-Q))) := by
  rw [transpose_mul,hs,mul_neg,transpose_sub,transpose_sub,transpose_one,
    sub_mul,sub_mul,one_mul,hp,hq,mul_sub,mul_sub,mul_one]

theorem boundary_change (hs : Jᵀ = -J) (hp : Pᵀ * J = J * P) (hq : Qᵀ * J = J * Q)
    (p : n) : boundary J (1-Q) (Pi.single p 1) +
      rawSource J hs (slopeForm (J * (P - (1-Q))) p) = boundary J P (Pi.single p 1) := by
  rw [slope_vector (kernel_skew hs hp hq),raw_vector,← mulVec_mulVec,sub_mulVec,
    mulVec_sub,map_sub,boundary,boundary]
  abel

theorem sea_gaussian (hs : Jᵀ = -J) (ho : Jᵀ * J = 1)
    (hP : IsStarProjection P) (hp : Pᵀ * J = J * P)
    (hQ : IsStarProjection Q) (hq : Qᵀ * J = J * Q)
    {Ω ψ : Wave n} (hΩ : acts (lineOp Q) Ω = Ω) (hψ : acts (lineOp P) ψ = ψ)
    (x : Grass n) :
    inner ℂ Ω (acts (rawSource J hs x) ψ) =
      inner ℂ Ω (acts (rawSource J hs Paper.top) ψ) *
        berezinOn (gaussianOn (J * (P - (1-Q))) * x) := by
  refine source_from_car _ (rawSource J hs) (reading Ω ψ)
    (fun p => boundary J (1-Q) (Pi.single p 1)) ?_ ?_ ?_ x
  · intro p q
    rw [gen,raw_vector]
    change antiB _ _ = _
    rw [boundary_mixed hs ho,single_dotProduct,one_mul,Pi.single_apply]
    by_cases h : p = q
    · simp [h]
    · simp [h]
  · intro p y
    change inner ℂ Ω (acts _ ψ) = 0
    rw [act_mul,← act_inner,boundary_bra hs ho hQ hq hΩ,inner_zero_left]
  · intro p y
    rw [boundary_change hs hp hq]
    change inner ℂ Ω (acts _ ψ) = 0
    rw [act_mul,boundary_ket hs ho hP hp hψ,map_zero,inner_zero_right]

end
end Paper.Occupied
