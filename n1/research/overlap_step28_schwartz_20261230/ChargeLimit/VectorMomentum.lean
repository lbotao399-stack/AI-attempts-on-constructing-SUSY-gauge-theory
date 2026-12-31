import ChargeLimit.Direction
import ChargeLimit.Pauli

/-! Lorentz covariance of physical momentum with the index placement
in Paper.Target. The Weyl matrix constructed from P has the same
transformation as a mixed charge bracket. -/
noncomputable section
open Paper Complex Matrix
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Frames

variable {T : QuantumTheory}

lemma intertwine (V : Kinematics T) (A : Spin) (x : X) (v : T.H) :
    T.poincare 0 A (T.poincare x 1 v) = T.poincare (L A x) 1 (T.poincare 0 A v) := by
  have h₁ := V.poincare_mul 0 x A 1
  have h₂ := V.poincare_mul (L A x) 0 1 A
  rw [zero_add,mul_one] at h₁
  simp only [WithLp.ofLp_zero,Matrix.mulVec_zero,WithLp.toLp_zero,add_zero,one_mul] at h₂
  exact congrArg (fun U : T.H ≃ₗᵢ[ℂ] T.H => U v) (h₁.symm.trans h₂)

theorem momentum_transform (W : IsWightman T) (A : Spin) (μ : Fin 4) (v : T.domain) :
    T.poincare 0 A (T.momentum μ v) =
      ∑ ν, (lorentz A ν μ : ℂ) • T.momentum ν (act (kin W) 0 A v) := by
  let U := (T.poincare 0 A).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let e := (EuclideanSpace.single μ (1:ℝ) : X)
  let b := act (kin W) 0 A v
  have hd : HasDerivAt (orbit T μ v) (tangent T μ v) 0 :=
    (W.momentum_domain μ _ v.property).hasDerivAt
  have he : U ∘ orbit T μ v = travel (T:=T) (L A e) b := by
    funext t
    change T.poincare 0 A (T.poincare (t • e) 1 v) = T.poincare (t • L A e) 1 (T.poincare 0 A v)
    rw [intertwine (kin W),map_smul]
  have hh := U.hasFDerivAt.comp_hasDerivAt 0 hd
  rw [he] at hh
  have ht := hh.unique (travel_deriv W (L A e) b)
  change T.poincare 0 A (-I • tangent T μ v) =
    ∑ ν, (lorentz A ν μ : ℂ) • (-I • tangent T ν b)
  change T.poincare 0 A (tangent T μ v) = _ at ht
  rw [map_smul,ht,Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  unfold e
  rw [L_col,← Complex.coe_smul,smul_comm]

def matrixP (T : QuantumTheory) (u v : T.domain) : Pauli.M :=
  ∑ μ, (2 * ⟪(u:T.H),T.momentum μ v⟫_ℂ) • sigma μ

lemma matrixP_apply (T : QuantumTheory) (u v : T.domain) (α β : Fin 2) :
    matrixP T u v α β = 2 * ∑ μ, sigma μ α β * ⟪(u:T.H),T.momentum μ v⟫_ℂ := by
  simp only [matrixP,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma sigma_row (A : Spin) (ν : Fin 4) :
    (A⁻¹).val * sigma ν * (A⁻¹).valᴴ = ∑ μ, (lorentz A ν μ : ℂ) • sigma μ := by
  simp only [Paper.sigma_transform,signs,inv_inv]

theorem matrixP_transform (W : IsWightman T) (A : Spin) (u v : T.domain) :
    matrixP T u v = (A⁻¹).val * matrixP T (act (kin W) 0 A u) (act (kin W) 0 A v) *
      (A⁻¹).valᴴ := by
  have he (μ : Fin 4) : ⟪(u:T.H),T.momentum μ v⟫_ℂ =
      ∑ ν, (lorentz A ν μ : ℂ) *
        ⟪(act (kin W) 0 A u:T.H),T.momentum ν (act (kin W) 0 A v)⟫_ℂ := by
    rw [← (T.poincare 0 A).inner_map_map (u:T.H) (T.momentum μ v),momentum_transform W]
    simp only [inner_sum,inner_smul_right,act_val]
  simp only [matrixP,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    sigma_row,he,Finset.mul_sum,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    congr 1
    ring

end ChargeLimit.Physical.Frames
