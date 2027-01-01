import ActualOldRecordCrossingRootedAxialRebound432
import ActualOldLocalInternalCurlEnergyBoundRebound432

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
theorem actualOldRecordCrossingCurlEnergy432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (e:Link N.val)(A:Cochain N.val)(x:Site N.val)(lift:Site N.val→LiftVector)
    (Faces:Finset (Site N.val × Fin 4 × Fin 4))(R:ℕ)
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
    |A e-actualFirstRecordRootedBondLinear432 D A|≤
      (1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*
        ((R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A Faces)):=by
  let δ:ℝ:=(R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A Faces)
  have hδ:0≤δ:=by dsimp [δ]; positivity
  let φ:=actualOldLocalAxialPotential432 A x lift
  have hcap (f:Link N.val)(hf:f=e ∨ f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
        (actualOldNativeTreeRoute432 L tag e.1) ∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
        (actualOldNativeTreeRoute432 L tag (advance e.1 e.2)) ∨
      f∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
      |(A-gradient φ) f|≤δ:=
    actualOldLocalAxialResidualUniform432 A x lift Faces R hRead f
      (hGeom f hf).1 (hGeom f hf).2.1 (hGeom f hf).2.2
  exact actualOldCrossingEdgeRootedAxialBound432 L hL hNM tag A φ δ hδ hTree D e
    hRootL hRootR (hcap e (Or.inl rfl))
    (fun f hf=>hcap f (Or.inr (Or.inl hf)))
    (fun f hf=>hcap f (Or.inr (Or.inr (Or.inl hf))))
    (fun f hf=>hcap f (Or.inr (Or.inr (Or.inr hf))))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRecordCrossingCurlEnergy432
