import XuGap.ActualOperators8Catalogue
import XuGap.OperatorLocality
noncomputable section
open Set
open scoped ComplexConjugate
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
/-- Literal Operators(8) homogeneous labels give exactly WardLocality on the same compact support. -/
theorem actualWardLocality_operators8 (K:ActualOperators8Labels F) : WardLocality F := by
  intro z V i f hf hs
  let W := Submodule.span ℂ (CoreField.act '' F.fields V)
  have hQ (a:Fin 2): gradedDiff (F.susy.Q a) (F.smear i f).act (F.parity i) ∈ W := by
    rw [K.qIdentity a i f hf]
    apply Submodule.subset_span
    exact ⟨F.smear (K.qLabel a i) f,⟨K.qLabel a i,f,hf,hs,rfl⟩,rfl⟩
  have hbar (a:Fin 2): gradedDiff (F.susy.bar a) (F.smear i f).act (F.parity i) ∈ W := by
    rw [K.barIdentity a i f hf]
    apply Submodule.subset_span
    exact ⟨F.smear (K.barLabel a i) f,⟨K.barLabel a i,f,hf,hs,rfl⟩,rfl⟩
  change _ ∈ W
  unfold Superalgebra.spin Superalgebra.spinQ Superalgebra.spinBar
  simp_rw [actualGradedDiff_add (S:=S),actualGradedDiff_smul (S:=S)]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hQ 0) (Submodule.smul_mem _ _ (hQ 1)))
    (Submodule.add_mem _ (hbar 0) (Submodule.smul_mem _ _ (hbar 1)))
#print axioms XuGap.actualWardLocality_operators8
end XuGap
