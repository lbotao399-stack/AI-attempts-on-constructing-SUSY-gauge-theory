import ActualOldNativeAnnularSameContourVariation432
import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldNativePhysicalInputInsertion432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section

/-- Same genuine registered original ell row. Simultaneous actual
transported Fourier row variation, with exact site/HistTwo/color
reassociation. No output-site cardinal or independent E matrix. -/
theorem actualOldNativeAnnularRegisteredEllVariation432:
    ∃C D:ℝ,1≤C∧1≤D∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],
      ∀(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
        (row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)
        (U:Config N.val)(w:ActualFrameInput N.val)(W Q0 Q1:Config M.val)(R:ℕ)(η Kc:ℝ),
      0<η→0≤Kc→
      (∀z a b,|actualPhysicalFourierCoefficient
        (restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)) z a b|≤
        Kc*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))→
      let P:=Kc*C*(3*D)*(1/(η/4))*Real.exp (η/4)*actualOldNativeLiftGeom432 (η/2)
      let X0:=registeredOrdinaryInput S step row v U U W Q0 R
      let X1:=registeredOrdinaryInput S step row v (actualOldPhysicalInsertedField432 U w) U W Q1 R
      ∀f:RegisteredFace N.val,∀c:Fin 3,
        ∑j:RegisteredFace N.val×Fin 3,|X1.ell (f,c) j-X0.ell (f,c) j|≤
          (Fintype.card (HistTwo×Fin 3):ℝ)*P*‖w‖:=by
  obtain ⟨C,D,hC,hD,hJ⟩:=actualOldNativeAnnularSameContourVariation432
  refine ⟨C,D,hC,hD,?_⟩
  intro N M _ _ S step row v U w W Q0 Q1 R η Kc hη hKc hFour P X0 X1 f c
  let T:=restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
  have h:=hJ N.val HistTwo HistTwo T U w R η Kc hη hKc hFour f.1 f.2 c
  refine le_trans ?_ h
  exact le_of_eq (Fintype.sum_equiv (Equiv.prodAssoc _ _ _) _ _ (fun j=>rfl))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRegisteredEllVariation432
