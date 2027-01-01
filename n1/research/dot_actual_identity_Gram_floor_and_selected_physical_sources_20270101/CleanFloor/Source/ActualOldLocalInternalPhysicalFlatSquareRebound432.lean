import ActualOldLocalFlatWeightedRowEnergyRebound432

/-! Native local internal-edge energy estimate from one and the
same positive physical face bank and actual old centered forest.
The finite local lift/face read geometry is an explicit receipt
and no pointwise flat Poincare premise is used. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualReplicaPlaquette851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldLocalInternalPhysicalFlatSquare432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (A:Cochain N.val)(x:Site N.val)(lift:Site N.val→LiftVector)
    (P:Finset (Site N.val × Fin 4 × Fin 4))(R:ℕ)
    (cd:ℝ)(hcd:0<cd)
    (hRead:∀a:List Step,a.length≤R→∀s t:Step,
      actualLinearSquareAxis432 s≠actualLinearSquareAxis432 t→
      (actualLinearSquareBase432 (endSigned x a) s t,
       min (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t),
       max (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))∈P)
    (e:Link N.val)
    (hTree:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0)
    (hParent:physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2))
    (hGeom:∀f:Link N.val,
      f=e ∨ f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
        (actualOldNativeTreeRoute432 L tag e.1) ∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
        (actualOldNativeTreeRoute432 L tag (advance e.1 e.2)) →
      endSigned x (canonicalRoute (lift f.1))=f.1 ∧
      SameLift (canonicalRoute (lift f.1)++[Sum.inl f.2])
        (canonicalRoute (lift (advance f.1 f.2))) ∧
      (canonicalRoute (lift f.1)++[Sum.inl f.2]).length+
        2*(canonicalRoute (lift (advance f.1 f.2))).length≤R):
    (A e)^2≤(384*((1+2*(4*(L-1):ℕ))*((R:ℝ)^2))^2/cd)*actualOldLocalFlatFineEnergy432 A P cd:=by
  let C:ℝ:=(1+2*(4*(L-1):ℕ))*((R:ℝ)^2)
  have hC:0≤C:=by dsimp [C]; positivity
  have h:=actualOldLocalInternalCurlEnergyBound432 L hL hNM tag A x lift P R hRead e hTree hParent hGeom
  have h':|A e|≤C*Real.sqrt (actualOldLocalCurlEnergy432 A P):=h.trans_eq (by dsimp [C]; ring)
  exact actualOldLocalFlatInternalWeightedSquare432 A P e C cd hC hcd h'
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalInternalPhysicalFlatSquare432
