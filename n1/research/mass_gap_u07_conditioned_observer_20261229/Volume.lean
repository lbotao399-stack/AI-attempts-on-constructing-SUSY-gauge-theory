import PairObserver.Equation

/-! Hilbert-Schmidt size in a chosen range. No spectral labels are counted. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm
variable {ι α γ : Type} [Fintype ι] [Fintype α] [Fintype γ]
open scoped InnerProductSpace
open LinearMap Finset
variable [DecidableEq ι] [DecidableEq α]

omit [DecidableEq α] in
theorem via_basis (A : Matrix α ι ℂ) :
    size A = ∑ j, ‖act A (EuclideanSpace.basisFun ι ℂ j)‖^2 := by
  rw [size_entries,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [PiLp.norm_sq_eq_of_L2,EuclideanSpace.basisFun_apply]
  apply sum_congr rfl
  intro i _
  change _ = ‖(A *ᵥ Pi.single j (1:ℂ)) i‖^2
  rw [Matrix.mulVec_single]
  simp

theorem size_range (A : Matrix α ι ℂ) (S : Submodule ℂ (vec α))
    (h : ∀ v, act A v ∈ S) :
    size A ≤ Module.finrank ℂ S * ‖A‖^2 := by
  let b := stdOrthonormalBasis ℂ S
  let e := EuclideanSpace.basisFun ι ℂ
  have a (i : ι) : ‖act A (e i)‖^2 =
      ∑ j, ‖⟪(b j : vec α),act A (e i)⟫_ℂ‖^2 :=
    (b.sum_sq_norm_inner ⟨act A (e i),h _⟩).symm
  have c (j) : ∑ i, ‖⟪(b j : vec α),act A (e i)⟫_ℂ‖^2 ≤ ‖A‖^2 := by
    have t (i : ι) : ‖⟪(b j : vec α),act A (e i)⟫_ℂ‖ =
        ‖⟪e i,act Aᴴ (b j)⟫_ℂ‖ := by
      rw [act, ← adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        norm_inner_symm]
      rfl
    simp_rw [t]
    rw [e.sum_sq_norm_inner]
    have w := acting Aᴴ (b j)
    rw [l2_opNorm_conjTranspose,Submodule.norm_coe,OrthonormalBasis.norm_eq_one,mul_one] at w
    exact pow_le_pow_left₀ (norm_nonneg _) w 2
  rw [via_basis]
  change ∑ i, ‖act A (e i)‖^2 ≤ _
  simp_rw [a]
  rw [sum_comm]
  exact (sum_le_sum (fun i _ => c i)).trans_eq (by simp)

variable [DecidableEq γ]

theorem narrow (B : Matrix α γ ℂ) (C : Matrix γ ι ℂ) :
    size (B * C) ≤ Fintype.card γ * ‖B * C‖^2 := by
  let S := LinearMap.range (Matrix.toEuclideanLin B)
  have c : Module.finrank ℂ S ≤ Fintype.card γ := by
    simpa [vec] using LinearMap.finrank_range_le (Matrix.toEuclideanLin B)
  refine (size_range (B*C) S ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr c) (sq_nonneg _))
  intro v
  rw [compose]
  exact ⟨act C v,rfl⟩

omit [DecidableEq α] in
theorem size_product (B : Matrix α γ ℂ) (C : Matrix γ ι ℂ) :
    size (B * C) ≤ ‖B‖^2 * size C := by
  rw [via_basis,via_basis,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [compose,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (acting _ _) 2

#print axioms PairObserver.via_basis
#print axioms PairObserver.size_range
#print axioms PairObserver.narrow
#print axioms PairObserver.size_product

end PairObserver
end
