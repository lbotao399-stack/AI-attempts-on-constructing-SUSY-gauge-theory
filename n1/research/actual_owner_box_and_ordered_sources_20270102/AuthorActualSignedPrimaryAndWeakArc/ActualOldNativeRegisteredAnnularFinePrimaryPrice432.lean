import ActualOldNativeAnnularSignedFineTaylor432
import ActualOldNativeAnnularNoiseTaylorPrice432
import ActualOldRegisteredOrdinaryInputCoreUnified432
/-! Same actual six-row primary fine residual and signed affine
linearization. The original M carry depends on the same copied
field and W, so cancels exactly. The true original fine Taylor
error is multiplied only by the literal sqrt(cdfine). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section

theorem actualOldNativeRegisteredAnnularFinePrimaryPrice432:
    ∃D:ℝ,1≤D∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],
      ∀(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
        (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
        (Ubar:Config N.val)(W:Config M.val)(Q0 Q1:Config M.val)(R:ℕ)
        (w:ActualFrameInput N.val)(h:ActualOldNativeAffineChannel432)
        (f:RegisteredFace N.val)(c:Fin 3),
      let U0:=actualOldNativeAffineSignedField432 Ubar h
      let U1:=actualOldNativeAffineSignedField432 (actualOldPhysicalInsertedField432 Ubar w) h
      let Ws:=actualOldNativeAffineSignedField432 W h
      let X0:=registeredOrdinaryInput S step row v U0 U0 Ws
        (actualOldNativeAffineSignedField432 Q0 h) R
      let X1:=registeredOrdinaryInput S step row v U1 U0 Ws
        (actualOldNativeAffineSignedField432 Q1 h) R
      let DF:=fun q:ActualOldDirectCol432 N=>actualOldNativeAffinePhysicalColumn432 Ubar h
        (fun p=>actualNativeCurvatureJet U0 f.1 (orderedFaceAxis f.2 0)
          (orderedFaceAxis f.2 1) p.1 p.2 c) q
      let residual0:=X0.eval.fine (f,0,c)-pull X0.eval (.inl (f,0,c))
      let residual1:=X1.eval.fine (f,0,c)-pull X1.eval (.inl (f,0,c))
      let affine:=residual0+Real.sqrt row.cdfine*(∑q:ActualOldDirectCol432 N,w q*DF q)
      |residual1-affine|≤Real.sqrt row.cdfine*
        (‖rawTopColorCoeffCLM432 c‖*(4*D)^2*(2*‖w‖)^2):=by
  obtain ⟨D,hD,hJ⟩:=actualOldNativeAnnularSignedFineTaylor432
  refine ⟨D,hD,?_⟩
  intro N M _ _ S step row v Ubar W Q0 Q1 R w h f c U0 U1 Ws X0 X1 DF residual0 residual1 affine
  have hT:=hJ N Ubar w h f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c
  have hp:pull X1.eval (.inl (f,0,c))=pull X0.eval (.inl (f,0,c)):=
    actualOldNativeRegisteredHeldPullFixed432 S step row v U1 U0 U0 Ws
      (actualOldNativeAffineSignedField432 Q1 h) (actualOldNativeAffineSignedField432 Q0 h) R (.inl (f,0,c))
  have hf0:X0.eval.fine (f,0,c)=Real.sqrt row.cdfine*
      faceK U0 f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c:=by
    simp [X0,Input.eval,physicalRows,registeredOrdinaryInput]
  have hf1:X1.eval.fine (f,0,c)=Real.sqrt row.cdfine*
      faceK U1 f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c:=by
    simp [X1,Input.eval,physicalRows,registeredOrdinaryInput]
  have he:residual1-affine=Real.sqrt row.cdfine*
      (faceK U1 f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c-
       faceK U0 f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c-
         ∑q:ActualOldDirectCol432 N,w q*DF q):=by
    unfold residual1 affine residual0
    rw [hp,hf0,hf1]
    ring
  rw [he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg _)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredAnnularFinePrimaryPrice432
