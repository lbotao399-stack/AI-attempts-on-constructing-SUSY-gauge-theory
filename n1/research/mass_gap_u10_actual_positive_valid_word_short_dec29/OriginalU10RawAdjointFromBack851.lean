import XuGap.OriginalU10SlabOSRead851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {V H:Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (R:V→ₗ[ℂ]H) (O B:H→L[ℂ]H)
 (A D:Module.End ℂ V)
 (hO:∀ u v,⟪R u,O (R v)⟫_ℂ=⟪R u,R (A v)⟫_ℂ)
 (hB:∀ u v,⟪R u,B (R v)⟫_ℂ=⟪R u,R (D v)⟫_ℂ)
 (hBack:ContinuousLinearMap.adjoint O=B)
include hO hB hBack in
/-- Exact raw reflected word adjoint is forced by the original physical
adjoint and the two literal raw prepend read identities. -/
theorem originalU10RawAdjointFromBack851 (u v:V):
    ⟪R (A u),R v⟫_ℂ=⟪R u,R (D v)⟫_ℂ:=by
  rw [←inner_conj_symm,←hO,inner_conj_symm,
    ←ContinuousLinearMap.adjoint_inner_right,hBack,hB]
#print axioms originalU10RawAdjointFromBack851
end
end XuGap.NativeSchwartz
