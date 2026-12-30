import Paper.Block

/-! Proposed exact shift identity for the new doubled fibre. This is the algebraic
contact conversion; direct-sum Berezin factorization and original normalized
latticeIntegral/source binding still need a strict target proof. -/
namespace Paper
open Matrix Complex
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- σ=ξ+λ, λ unchanged, determinant one. -/
def fiberShift : Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ :=
  fromBlocks 1 1 0 1

theorem fiberShift_det : det (fiberShift (N:=N))=1 := by
  unfold fiberShift
  rw [det_fromBlocks_zero₂₁,det_one,det_one,one_mul]

/-- Exact algebraic splitting into an independent fixed contact Gaussian and the
original massless overlap form, valid also when D has zero modes. -/
theorem fiberShift_kernel : (fiberShift (N:=N))ᵀ * kernel cut U * fiberShift =
    fromBlocks (-onSpin chargeConj) 0 0 (onSpin chargeConj * overlap cut U) := by
  unfold fiberShift kernel
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [transpose_one,transpose_zero,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero]
  congr 1 <;> noncomm_ring

/-- Thus the auxiliary observable becomes a contact-smoothed expression in λ:
exact at finite cutoff, before any normalized scalar or Wick pairing. -/
theorem fiber_shift_value (A : Grassmann N) : fiber cut U A =
    berezinOn (gaussianOn (fromBlocks (-onSpin chargeConj) 0 0 (onSpin chargeConj * overlap cut U)) *
      subst (fromCols (1 : FieldOp N) 1) A) := by
  have h := berezin_subst (fiberShift (N:=N)) (gaussianOn (kernel cut U) * subst first A)
  rw [fiberShift_det,one_mul,map_mul,gaussian_subst,fiberShift_kernel,subst_comp] at h
  have e : (first : Matrix (Component N) (Component N ⊕ Component N) ℂ)*fiberShift = fromCols 1 1 := by
    unfold first fiberShift
    rw [mul_fromCols_fromBlocks]
    simp
  rw [e] at h
  exact h.symm

end
end Paper
