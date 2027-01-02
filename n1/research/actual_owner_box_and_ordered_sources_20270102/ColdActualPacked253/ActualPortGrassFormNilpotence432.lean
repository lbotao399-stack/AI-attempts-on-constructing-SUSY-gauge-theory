import ActualPortGrassmannCreation432
import Mathlib.LinearAlgebra.Dimension.Finite
/-! Finite exterior quadratic form is nilpotent by dimension, for
arbitrary coefficients. This is the exact analytic exponential
termination bound, independent of gauge configuration. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 700000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortExteriorAboveDimension432(k:ℕ)(hk:Fintype.card n<k):
    (⋀[ℂ]^k (n→ℂ)) = ⊥ :=by
  rw [←ExteriorAlgebra.ιMulti_span_fixedDegree]
  apply le_antisymm _ bot_le
  rw [Submodule.span_le]
  rintro x ⟨v,rfl⟩
  have hn:¬LinearIndependent ℂ v:=by
    intro hv
    have h:=hv.fintype_card_le_finrank
    simp at h
    omega
  simpa using ((ExteriorAlgebra.ιMulti ℂ k).map_linearDependent v hn)

theorem actualPortGrassFormNilpotence432(A:Op n)(k:ℕ)(hk:Fintype.card n<2*k):
    actualPortGrassForm432 A^k=0:=by
  let S:=LinearMap.range (ExteriorAlgebra.ι ℂ : (n→ℂ)→ₗ[ℂ]actualPortGrass432 n)
  have hgen(i:n):actualPortGrassGen432 i∈S:=⟨Pi.single i 1,rfl⟩
  have hF:actualPortGrassForm432 A∈S^2:=by
    unfold actualPortGrassForm432
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.smul_mem
    rw [pow_succ,pow_one]
    exact Submodule.mul_mem_mul (hgen i) (hgen j)
  have h:=Submodule.pow_mem_pow (S^2) hF k
  rw [←pow_mul] at h
  change actualPortGrassForm432 A^k∈(⋀[ℂ]^(2*k) (n→ℂ)) at h
  rw [actualPortExteriorAboveDimension432 (n:=n) (2*k) hk] at h
  simpa using h
end
end Paper
#print axioms Paper.actualPortExteriorAboveDimension432
#print axioms Paper.actualPortGrassFormNilpotence432
