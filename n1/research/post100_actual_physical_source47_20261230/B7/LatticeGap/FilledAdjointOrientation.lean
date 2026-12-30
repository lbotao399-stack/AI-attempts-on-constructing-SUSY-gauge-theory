import LatticeGap.FilledPauliTrace
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open Complex
namespace LatticeGap.FilledAdjointOrientation
theorem conjugate_mul (u : SU2) (X Y : Mat2) :
    (fundamental u*X*star (fundamental u))*(fundamental u*Y*star (fundamental u)) =
      fundamental u*(X*Y)*star (fundamental u) := by
  calc
    _ = fundamental u * X * (star (fundamental u) * fundamental u) * Y * star (fundamental u) := by noncomm_ring
    _ = _ := by simp only [fund_unitaryL,mul_one,mul_assoc]

theorem adjoint_trace_triple (u : SU2) (i j k : Fin 3) :
    Matrix.trace ((fundamental u*colorBasis i*star (fundamental u))*
      (fundamental u*colorBasis j*star (fundamental u))*
      (fundamental u*colorBasis k*star (fundamental u))) =
      Matrix.trace (colorBasis i*colorBasis j*colorBasis k) := by
  rw [conjugate_mul,conjugate_mul,Matrix.trace_mul_comm,←mul_assoc,fund_unitaryL,one_mul]

theorem adjoint_eps (u : SU2) (i j k : Fin 3) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      eps a b c * (adjColor u a i : ℂ) * (adjColor u b j : ℂ) *
        (adjColor u c k : ℂ)) = eps i j k := by
  have ht := adjoint_trace_triple u i j k
  rw [adjoint_expand,adjoint_expand,adjoint_expand,basis_trace_eps] at ht
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,
    Matrix.trace_sum,Matrix.trace_smul,basis_trace_eps,smul_eq_mul] at ht
  have hs :
      (2:ℂ) * (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        eps a b c * (adjColor u a i : ℂ) * (adjColor u b j : ℂ) * (adjColor u c k : ℂ)) =
      ∑ c : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3,
        (adjColor u c k : ℂ) * ((adjColor u b j : ℂ) * ((adjColor u a i : ℂ) * (2*eps a b c))) := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (adjColor u c k : ℂ) * ((adjColor u b j : ℂ) * ((adjColor u a i : ℂ) * (2*eps a b c))) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = ∑ a : Fin 3, ∑ c : Fin 3, ∑ b : Fin 3,
          (adjColor u c k : ℂ) * ((adjColor u b j : ℂ) * ((adjColor u a i : ℂ) * (2*eps a b c))) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
      _ = ∑ c : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (adjColor u c k : ℂ) * ((adjColor u b j : ℂ) * ((adjColor u a i : ℂ) * (2*eps a b c))) := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.sum_comm]
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (hs.trans ht)

#print axioms basis_trace_eps
#print axioms conjugate_mul
#print axioms adjoint_trace_triple
#print axioms adjoint_eps
end LatticeGap.FilledAdjointOrientation
end
