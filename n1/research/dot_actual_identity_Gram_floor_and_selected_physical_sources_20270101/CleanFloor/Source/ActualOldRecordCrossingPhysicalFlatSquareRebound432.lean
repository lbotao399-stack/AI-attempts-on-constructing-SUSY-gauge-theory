import ActualOldLocalFlatWeightedRowEnergyRebound432

/-! Actual old original protected record D crossing estimate, with
literal complete all-order physical reference and connector roster.
The same positive physical fine-face bank controls all actual lifts.
No independent pointwise flat row bound. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
theorem actualOldRecordCrossingPhysicalFlatSquare432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (e:Link N.val)(A:Cochain N.val)(x:Site N.val)(lift:Site N.val→LiftVector)
    (Faces:Finset (Site N.val × Fin 4 × Fin 4))(R:ℕ)
    (cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hRead:∀a:List Step,a.length≤R→∀s t:Step,
      actualLinearSquareAxis432 s≠actualLinearSquareAxis432 t→
      (actualLinearSquareBase432 (endSigned x a) s t,
       min (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t),
       max (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))∈Faces)
    (hTree:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0)
    (hRootL:D.rootL=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (hRootR:D.rootR=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
    (hGeom:∀f:Link N.val,
      f=e ∨ f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
        (actualOldNativeTreeRoute432 L tag e.1) ∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
        (actualOldNativeTreeRoute432 L tag (advance e.1 e.2)) ∨
      f∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis→
      endSigned x (canonicalRoute (lift f.1))=f.1 ∧
      SameLift (canonicalRoute (lift f.1)++[Sum.inl f.2])
        (canonicalRoute (lift (advance f.1 f.2))) ∧
      (canonicalRoute (lift f.1)++[Sum.inl f.2]).length+
        2*(canonicalRoute (lift (advance f.1 f.2))).length≤R):
    (A e)^2≤(768*((1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*(R:ℝ)^2)^2/cd)*
      actualOldLocalFlatFineEnergy432 A Faces cd+
      (768/κ)*actualOldLocalFlatNoiseEnergy432 D A κ:=by
  have h:=actualOldRecordCrossingCurlEnergy432 L hL hNM tag D e A x lift Faces R hRead hTree hRootL hRootR hGeom
  let C:ℝ:=(1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*(R:ℝ)^2
  have hC:0≤C:=by dsimp [C]; positivity
  have h':|A e-actualFirstRecordRootedBondLinear432 D A|≤C*Real.sqrt (actualOldLocalCurlEnergy432 A Faces):=by
    exact h.trans_eq (by dsimp [C]; ring)
  have hv:=actualOldLocalFlatCrossingWeightedSquare432 D A Faces e C cd κ hC hcd hκ h'
  simpa only [C,div_one] using hv
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRecordCrossingPhysicalFlatSquare432
