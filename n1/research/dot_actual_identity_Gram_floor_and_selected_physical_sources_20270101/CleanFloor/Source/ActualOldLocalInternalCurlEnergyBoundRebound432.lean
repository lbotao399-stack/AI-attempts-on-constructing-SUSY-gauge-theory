import ActualOldLocalPhysicalCurlCapRebound432
import ActualOldLocalTreeRootedGapCoreRebound432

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
variable {n:ℕ}[NeZero n]
theorem actualOldLocalAxialResidualUniform432
    (A:Cochain n)(x:Site n)(lift:Site n→LiftVector)
    (P:Finset (Site n × Fin 4 × Fin 4))(R:ℕ)
    (hRead:∀a:List Step,a.length≤R→∀s t:Step,
      actualLinearSquareAxis432 s≠actualLinearSquareAxis432 t→
      (actualLinearSquareBase432 (endSigned x a) s t,
       min (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t),
       max (actualLinearSquareAxis432 s) (actualLinearSquareAxis432 t))∈P)
    (e:Link n)
    (hStart:endSigned x (canonicalRoute (lift e.1))=e.1)
    (hLift:SameLift (canonicalRoute (lift e.1)++[Sum.inl e.2])
      (canonicalRoute (lift (advance e.1 e.2))))
    (hLen:(canonicalRoute (lift e.1)++[Sum.inl e.2]).length+
        2*(canonicalRoute (lift (advance e.1 e.2))).length≤R):
    |actualOldLocalAxialResidual432 A x lift e|≤(R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A P):=by
  let D:=Real.sqrt (actualOldLocalCurlEnergy432 A P)
  have hD:0≤D:=Real.sqrt_nonneg _
  have hc:=actualOldLocalPositiveCurlPrefixCap432 A P x R hRead
  have hc':ActualLocalPrefixSquareCap432 A x
    ((canonicalRoute (lift e.1)++[Sum.inl e.2]).length+
        2*(canonicalRoute (lift (advance e.1 e.2))).length) D:=by
    intro a ha s t
    exact hc a (ha.trans hLen) s t
  have h:=actualOldLocalAxialResidualRead432 A x lift e D hD hStart hLift hc'
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hD
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLen) 2

end
section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldLocalInternalCurlEnergyBound432
    (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
    (A:Cochain N.val)(x:Site N.val)(lift:Site N.val→LiftVector)
    (P:Finset (Site N.val × Fin 4 × Fin 4))(R:ℕ)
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
    |A e|≤(1+2*(4*(L-1):ℕ))*((R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A P)):=by
  let δ:ℝ:=(R:ℝ)^2*Real.sqrt (actualOldLocalCurlEnergy432 A P)
  have hδ:0≤δ:=by dsimp [δ]; positivity
  have hcap (f:Link N.val)(hf:f=e ∨ f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM e.1)
        (actualOldNativeTreeRoute432 L tag e.1) ∨
      f∈actualRouteReads (actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
        (actualOldNativeTreeRoute432 L tag (advance e.1 e.2))):
      |(A-gradient (actualOldLocalAxialPotential432 A x lift)) f|≤δ:=
    actualOldLocalAxialResidualUniform432 A x lift P R hRead f
      (hGeom f hf).1 (hGeom f hf).2.1 (hGeom f hf).2.2
  exact actualOldInternalEdgeAxialBound432 L hL hNM tag A
    (actualOldLocalAxialPotential432 A x lift) δ hδ hTree e hParent
    (hcap e (Or.inl rfl)) (fun f hf=>hcap f (Or.inr (Or.inl hf)))
    (fun f hf=>hcap f (Or.inr (Or.inr hf)))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalAxialResidualUniform432
#print axioms Step17Source.Occupied.Marked.actualOldLocalInternalCurlEnergyBound432
