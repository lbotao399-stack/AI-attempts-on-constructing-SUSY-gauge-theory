import ActualOldOrdinaryOriginalCorrectedKTSplit432
/-! All original flat paired product labels retained. Zero Gin and
zero wave do not delete any branch. Actual corrector and band leaves
are scalar times the same full color identity, including zero.
This is not the signed full flat Fourier convolution theorem. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}{Read:Type}
theorem actualOldOrdinaryOriginalCorrectorFlat432(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(ζ:ℂ)
    (cut:Fin 4→ZMod N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ):
    actualOldOrdinaryOriginalFlatPathScalar432
      (actualOldOrdinaryOriginalContourCorrectorBank432 N M s tail ζ (fun _=>1) cut readF a):=by
  intro i j p
  unfold actualOldOrdinaryOriginalContourCorrectorBank432
  dsimp only []
  split
  · rw [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one]
    exact ⟨_,rfl⟩
  · exact ⟨0,by simp⟩

theorem actualOldOrdinaryOriginalScaleZeroFlat432{I J:Type}(A:ActualCountableColorPath I J Read):
    actualOldOrdinaryOriginalFlatPathScalar432 (A.scale 0):=by
  intro i j p
  exact ⟨0,by simp [ActualCountableColorPath.scale]⟩

theorem actualOldOrdinaryOriginalColorStationaryBFlat432(G P:ActualOldOrdinaryOriginalFineBank432 N Read)
    (hP:actualOldOrdinaryOriginalFlatPathScalar432 P):
    actualOldOrdinaryOriginalFlatPathScalar432 (actualOldOrdinaryOriginalColorStationaryB432 (G.scale 0) P):=by
  unfold actualOldOrdinaryOriginalColorStationaryB432 actualOldOrdinaryOriginalColorStationaryC432
  apply actualOldOrdinaryOriginalFlatPathAdd432 _ _ actualOldOrdinaryOriginalFlatPathOne432
  apply actualOldOrdinaryOriginalFlatPathMul432 _ _ _ hP
  apply actualOldOrdinaryOriginalFlatPathMul432 _ _ _ (actualOldOrdinaryOriginalScaleZeroFlat432 _)
  apply actualOldOrdinaryOriginalFlatPathAdd432 _ _ actualOldOrdinaryOriginalFlatPathOne432
  exact actualOldOrdinaryOriginalFlatPathScale432 _ _ hP

theorem actualOldOrdinaryOriginalCompressionProductFlat432
    (S:ActualCountableColorPath (ActualOldOrdinaryOriginalNativeSpin432 N) (ActualOldOrdinaryOriginalNativeSpin432 M) Read)
    (P G:ActualOldOrdinaryOriginalFineBank432 N Read)(H:ActualOldOrdinaryOriginalFineBank432 M Read)
    (z ζ:ℂ)(A:ActualCountableColorPath (ActualOldOrdinaryOriginalCompression432 N M) (ActualOldOrdinaryOriginalCompression432 N M) Read)
    (hS:actualOldOrdinaryOriginalFlatPathScalar432 S)(hP:actualOldOrdinaryOriginalFlatPathScalar432 P)
    (hH:actualOldOrdinaryOriginalFlatPathScalar432 H)(hA:actualOldOrdinaryOriginalFlatPathScalar432 A):
    actualOldOrdinaryOriginalFlatPathScalar432 (actualOldOrdinaryOriginalCompressionProduct432 S P (G.scale 0) H z ζ A):=by
  have hB:=actualOldOrdinaryOriginalColorStationaryBFlat432 G P hP
  unfold actualOldOrdinaryOriginalCompressionProduct432 actualOldOrdinaryOriginalColorGram432
  apply actualOldOrdinaryOriginalFlatPathMul432 _ _ _ hA
  apply actualOldOrdinaryOriginalFlatPathAdd432
  · apply actualOldOrdinaryOriginalFlatPathAdd432
    · apply actualOldOrdinaryOriginalFlatPathMul432
      · apply actualOldOrdinaryOriginalFlatPathMul432 _ _ _ hP
        exact actualOldOrdinaryOriginalFlatPathMul432 _ _ (actualOldOrdinaryOriginalColorAFFlat432 S hS z) hB
      · apply actualOldOrdinaryOriginalFlatPathAdj432
        exact actualOldOrdinaryOriginalFlatPathMul432 _ _ (actualOldOrdinaryOriginalColorAFFlat432 S hS (star z)) hB
    · apply actualOldOrdinaryOriginalFlatPathMul432
      · apply actualOldOrdinaryOriginalFlatPathMul432 _ _ (actualOldOrdinaryOriginalColorAGFlat432 S hS z)
        exact actualOldOrdinaryOriginalFlatPathAdd432 _ _ actualOldOrdinaryOriginalFlatPathOne432
          (actualOldOrdinaryOriginalFlatPathScale432 _ _ hH)
      · exact actualOldOrdinaryOriginalFlatPathAdj432 _ (actualOldOrdinaryOriginalColorAGFlat432 S hS (star z))
  · exact actualOldOrdinaryOriginalFlatPathScale432 _ _ actualOldOrdinaryOriginalFlatPathOne432

theorem actualOldOrdinaryOriginalCompressionPairedFlatScalar432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)
    (Vf Vcolumn:((Fin 4→ZMod N)×Fin 4)→SU2)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K a:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ActualOldOrdinaryOriginalFineBank432 N Read)(z ζ:ℂ):
    actualOldOrdinaryOriginalFlatPathScalar432
      (actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf Vcolumn Ustar cutF cutC η K a readF readColumn readC Gin z ζ).flat:=by
  apply actualOldOrdinaryOriginalCompressionProductFlat432
  · exact actualOldOrdinaryOriginalVariableColumnFlat432 N M s.L (s.J-1) cutF readColumn a
  · exact actualOldOrdinaryOriginalBandProjectionFlat432 N tail cutF η K readF 1 a
  · exact actualOldOrdinaryOriginalBandProjectionFlat432 M (s::tail) cutC η K readC s.L a
  · exact actualOldOrdinaryOriginalCorrectorFlat432 s tail ζ cutF readColumn a
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCorrectorFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalScaleZeroFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalColorStationaryBFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionProductFlat432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionPairedFlatScalar432
