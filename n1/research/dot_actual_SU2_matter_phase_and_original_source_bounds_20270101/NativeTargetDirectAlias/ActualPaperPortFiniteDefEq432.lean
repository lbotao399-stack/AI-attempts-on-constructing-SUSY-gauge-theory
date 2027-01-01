import Paper.Target
import Paper.Grassmann
import ActualPortMatterSlotFrameReindex432
import ActualPortWilsonNormalizedIntegralLight432
import ActualPortGrassmannFockNormalized432

/-! Exact binding of the lightweight native finite-sector bridges
to the actual imported Paper definitions. Same fixed target's
group/links/operator, Haar, Wilson cutoff and Grassmann algebra. -/
namespace Paper
open YM YM.CF YM.CF.Lat Matrix MeasureTheory
noncomputable section
set_option maxHeartbeats 300000

theorem actualPaperPauliDefEq432 : actualPortTargetPauli432=pauli := rfl
theorem actualPaperAdjointDefEq432 (g:SU2):actualPortTargetAdjoint432 g=adjoint g:=rfl
theorem actualPaperHaarDefEq432 : actualPortTargetHaarLight432=haar:=rfl
theorem actualPaperGaugeMeasureDefEq432 (N:ℕ+):
    actualPortTargetGaugeMeasureLight432 N=gaugeMeasure N:=rfl
theorem actualPaperFineLinksDefEq432 {N:ℕ+}(U:GaugeField (N*2)):
    actualPortTargetFineLink432 U=fermionLinks U:=rfl
theorem actualPaperWilsonWeightDefEq432 {N:ℕ+}(β:ℝ)(c:SU2→ℝ)(U:GaugeField N):
    actualPortTargetWilsonWeight432 β c U=wilsonWeight β c U:=rfl

theorem actualPaperNativeColorHomDefEq432:
    actualPortRealColorHom432=adjointHom.comp actualPortSU2MatrixEquiv432.toMonoidHom := by
  ext u : 1
  apply Subtype.ext
  exact (actualPortRealColorHomLiteral432 u).trans (actualPaperAdjointDefEq432 _)

theorem actualPaperNativeFrameDefEq432 {N:ℕ+}(U:YM.Wilson.Config YM.CF.SU.group N)(cut:Lattice N):
    frame actualPortRealColorHom432 U cut=frame adjointHom (actualPortNativeGaugeField432 U) cut := by
  rw [actualPaperNativeColorHomDefEq432]
  rfl

theorem actualPaperNativeOverlapDefEq432 {N:ℕ+}(U:YM.Wilson.Config YM.CF.SU.group N)(cut:Lattice N)
    (hs:Safe (frame YM.CF.SU.matter U cut).H)(hr:Regular (actualPortNativeGaugeField432 U)):
    twist (actualPortColorChange432 N actualPortColorPauliUnitary432)
      (actualIndexReindex432 (actualPortMatterFieldEquiv432 N) (frame YM.CF.SU.matter U cut).overlap)=
      overlap cut (actualPortNativeGaugeField432 U) := by
  rw [actualPortMatterRealOverlap432 U cut hs,actualPaperNativeFrameDefEq432]
  exact overlap_is cut (actualPortNativeGaugeField432 U) hr

section
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPaperGrassGenDefEq432 (i:n):actualPortGrassGen432 i=gen i:=rfl
theorem actualPaperGrassGaussianDefEq432 (C:Op n):actualPortGrassGaussian432 C=gaussianOn C:=rfl
theorem actualPaperBerezinDefEq432 : (actualPortBerezinLight432:actualPortGrass432 n→ₗ[ℂ]ℂ)=berezinOn:=rfl
theorem actualPaperFockInsert432 (C:Op n)(O:Grass n):
    (acts (actualPortCreationAlg432 O) (YM.CF.Fock.pairWave C)).ofLp Finset.univ=
      actualPortOrientationLight432 (n:=n)*berezinOn (O*gaussianOn C):=by
  rw [actualPortFockTopInsert432,actualPaperBerezinDefEq432,actualPaperGrassGaussianDefEq432]
end
end
end Paper
#print axioms Paper.actualPaperNativeOverlapDefEq432
#print axioms Paper.actualPaperFockInsert432
