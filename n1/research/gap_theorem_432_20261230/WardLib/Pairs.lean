import GoT.Stmt.RotationCovariance
import WardDag.Terms
import WardLib.Turn

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

/-! Unitary pairs act transitively on orthonormal pairs of directions, and the derivative along a direction is
covariant. Used by N7. -/

namespace GoT.WardProof.Pairs

open Theory Pole

/-- the polar form of the determinant -/
def pr (M N : M2) : ℂ := (M 0 0 * N 1 1 + M 1 1 * N 0 0 - M 0 1 * N 1 0 - M 1 0 * N 0 1) / 2

theorem eucC_val (w : Fin 4 → ℂ) : eucC w = !![w 0 - I * w 3, -(I * w 1) - w 2; -(I * w 1) + w 2, w 0 + I * w 3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eucC, tm, pauli, Fin.sum_univ_four] <;> ring

theorem pr_eucC (x y : Fin 4 → ℂ) : pr (eucC x) (eucC y) = ∑ μ, x μ * y μ := by
  rw [eucC_val, eucC_val]
  simp [pr, Fin.sum_univ_four]
  linear_combination -(x 1 * y 1 + x 3 * y 3) * I_sq

theorem euc_eucC (x : E4) : euc x = eucC fun μ => (x μ : ℂ) := by rw [euc_val, eucC_val]

theorem pr_act (A B M N : M2) : pr (A * M * Bᵀ) N = pr M (A.adjugate * N * B.adjugateᵀ) := by
  simp only [pr, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  simp
  ring

variable {T : Theory}

/-- The derivative along a direction is covariant. -/
theorem der_rot (RC : Stmt.RotationCovariance) (h : Core T) (g : SL2 × SL2) (η η' : E4)
    (e : euc η' = g.1.1 * euc η * g.2.1ᵀ) (X : T.L) :
    T.rot g (∑ μ, (η μ : ℂ) • T.der μ X) = ∑ μ, (η' μ : ℂ) • T.der μ (T.rot g X) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let u : Fin 4 → ℂ := fun μ => ℓ (T.rot g (T.der μ X))
  let d : Fin 4 → ℂ := fun μ => ℓ (T.der μ (T.rot g X))
  have k : eucC u = g.1.1.adjugate * eucC d * g.2.1.adjugateᵀ := by
    ext α α'
    have := congrArg ℓ ((RC T h g.1 g.2 X).1 α α')
    simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, Matrix.SpecialLinearGroup.coe_inv] at this
    have l : eucC u α α' = ∑ μ, tm μ α α' * ℓ (T.rot g (T.der μ X)) := by
      simp [eucC, Matrix.sum_apply, u, mul_comm]
    have r (β β') : eucC d β β' = ∑ μ, tm μ β β' * ℓ (T.der μ (T.rot g X)) := by
      simp [eucC, Matrix.sum_apply, d, mul_comm]
    rw [l]
    refine this.trans ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, r]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    change _ * _ * (∑ x, tm x _ _ * ℓ (T.der x (T.rot g X))) = _
    ring
  have a : ∑ μ, (η μ : ℂ) * u μ = ∑ μ, (η' μ : ℂ) * d μ := by
    rw [← pr_eucC, ← pr_eucC, ← euc_eucC, ← euc_eucC, e, pr_act, k]
  simpa [map_sum, map_smul, sub_eq_zero, u, d] using a

theorem sq_neg {M : M2} (t : M.trace = 0) (d : M.det = 1) : M * M = -1 := by
  rw [Matrix.trace_fin_two] at t
  rw [Matrix.det_fin_two] at d
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * t - d
  · linear_combination M 0 1 * t
  · linear_combination M 1 0 * t
  · linear_combination M 1 1 * t - d

def e₂ : E4 := EuclideanSpace.single 2 1

def e₁' : E4 := EuclideanSpace.single 1 1

theorem n1 : ‖e₁'‖ = 1 := by simp [e₁']

theorem n2 : ‖e₂‖ = 1 := by simp [e₂]

theorem v1 : euc e₁' = !![0, -I; -I, 0] := by rw [euc_val]; simp [e₁']

theorem v2 : euc e₂ = !![0, -1; 1, 0] := by rw [euc_val]; simp [e₂]

def P0 : SL2 := A e₂ n2 * (A e₁' n1)⁻¹

theorem P0_val : P0.1 = !![I, 0; 0, -I] ∨ P0.1 = !![-I, 0; 0, I] := by
  have : P0.1 = euc e₂ * (euc e₁').adjugate := by
    simp only [P0, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]; rfl
  rw [this, v1, v2]
  simp [Matrix.adjugate_fin_two_of]

theorem trace_adj (M N : M2) : (M * N.adjugate).trace = 2 * pr M N := by
  simp [Matrix.trace_fin_two, pr, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem inv_u {C : SL2} (h : C.1 ∈ unitary M2) : (C⁻¹).1 ∈ unitary M2 := by
  have e : (C⁻¹).1 = star C.1 := by
    have a : (C⁻¹).1 * C.1 = 1 := congrArg Subtype.val (inv_mul_cancel C)
    calc (C⁻¹).1 = (C⁻¹).1 * (C.1 * star C.1) := by rw [Unitary.mul_star_self_of_mem h, mul_one]
      _ = star C.1 := by rw [← mul_assoc, a, one_mul]
  rw [e]; exact Unitary.star_mem h

/-- A traceless special unitary matrix is conjugate to `P0`. -/
theorem conj_P0 (Q : SL2) (u : Q.1 ∈ unitary M2) (t : Q.1.trace = 0) :
    ∃ a : SL2, a.1 ∈ unitary M2 ∧ a * P0 = Q * a := by
  have pu : P0.1 ∈ unitary M2 := mul_mem (A_unitary _ _) (inv_u (A_unitary _ _))
  have pt : P0.1.trace = 0 := by rcases P0_val with h | h <;> rw [h] <;> simp [Matrix.trace_fin_two]
  have q2 := sq_neg t Q.det_coe
  have p2 := sq_neg pt P0.det_coe
  obtain ⟨v, hv⟩ := Turn.unitary_euc (Q * P0) (mul_mem u pu)
  have hv : Q.1 * P0.1 = euc v := hv
  by_cases h : pole = v
  · refine ⟨A e₁' n1, A_unitary _ _, Subtype.ext ?_⟩
    rw [← h, euc_pole] at hv
    have : Q.1 = -P0.1 := by
      calc Q.1 = -(Q.1 * (P0.1 * P0.1)) := by rw [p2]; simp
        _ = -P0.1 := by rw [← mul_assoc, hv, one_mul]
    change euc e₁' * P0.1 = Q.1 * euc e₁'
    rw [this, v1]
    rcases P0_val with h | h <;> rw [h] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · have n0 : ‖pole - v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
    have nn : ‖‖pole - v‖⁻¹ • (pole - v)‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    refine ⟨A _ nn, A_unitary _ _, Subtype.ext ?_⟩
    have ev : euc (pole - v) = 1 - Q.1 * P0.1 := by
      rw [hv, sub_eq_add_neg, sub_eq_add_neg, ← euc_neg, ← euc_pole]
      simp only [euc, PiLp.add_apply, ofReal_add, add_smul, Finset.sum_add_distrib]
    change euc _ * P0.1 = Q.1 * euc _
    rw [euc_smul, ev, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    calc (1 - Q.1 * P0.1) * P0.1 = P0.1 - Q.1 * (P0.1 * P0.1) := by noncomm_ring
      _ = Q.1 - (Q.1 * Q.1) * P0.1 := by rw [p2, q2]; noncomm_ring
      _ = _ := by noncomm_ring

/-- Unitary pairs act transitively on orthonormal pairs. -/
theorem trans2 {w η : E4} (hw : ‖w‖ = 1) (hη : ‖η‖ = 1) (o : ⟪w, η⟫_ℝ = 0) :
    ∃ g : SL2 × SL2, g.1.1 ∈ unitary M2 ∧ g.2.1 ∈ unitary M2 ∧
      euc w = g.1.1 * euc e₁' * g.2.1ᵀ ∧ euc η = g.1.1 * euc e₂ * g.2.1ᵀ := by
  let W := A w hw
  let H := A η hη
  let E := A e₁' n1
  have uW : W.1 ∈ unitary M2 := A_unitary _ _
  have uH : H.1 ∈ unitary M2 := A_unitary _ _
  have uE : E.1 ∈ unitary M2 := A_unitary _ _
  have t : (H * W⁻¹).1.trace = 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, trace_adj]
    change 2 * pr (euc η) (euc w) = 0
    rw [euc_eucC, euc_eucC, pr_eucC]
    have : ((⟪w, η⟫_ℝ : ℝ) : ℂ) = 0 := by rw [o]; simp
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofReal_sum, ofReal_mul] at this
    rw [mul_eq_zero]; right
    exact this
  obtain ⟨a, ua, ha⟩ := conj_P0 (H * W⁻¹) (mul_mem uH (inv_u uW)) t
  let B := E⁻¹ * a⁻¹ * W
  have uB : B.1 ∈ unitary M2 := mul_mem (mul_mem (inv_u uE) (inv_u ua)) uW
  refine ⟨(a, B.transpose), ua, ?_, ?_, ?_⟩
  · change B.1ᵀ ∈ unitary M2
    have k := Unitary.mem_iff.mp uB
    have sB : star B.1ᵀ = (star B.1)ᵀ := by ext i j; simp [Matrix.star_apply]
    rw [Unitary.mem_iff, sB, ← Matrix.transpose_mul, ← Matrix.transpose_mul, k.1, k.2]
    simp
  · change W.1 = a.1 * E.1 * B.1ᵀᵀ
    rw [Matrix.transpose_transpose, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    congr 1; simp only [B]; group
  · change H.1 = a.1 * (A e₂ n2).1 * B.1ᵀᵀ
    rw [Matrix.transpose_transpose, ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    have : A e₂ n2 = P0 * E := by simp only [P0, E]; group
    rw [this]; simp only [B, ← mul_assoc]; rw [ha]; group

end GoT.WardProof.Pairs
