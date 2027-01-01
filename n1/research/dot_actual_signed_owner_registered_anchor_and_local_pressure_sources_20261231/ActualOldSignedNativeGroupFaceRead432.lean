import ActualOldSignedFlagOwnerMagnitude432
import ActualOwnerOriginalHeldHaar432
import ActualOldSharpSignedRegisteredFaceCovariance432

/-! Native group (not just matrix sharp marker) face read under the
actual sourceConfig at the same cut. The exact Paper→native
multiplicative equivalence is the original owner Haar bridge;
no new gauge-group law. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : PseudoMetricSpace (XuGap.ActualGeneratedSeedGeometry851.NativeSite N.val):=
  XuGap.ActualGeneratedSeedGeometry851.nativeCoarseMetric N.val
local notation "H" => ActualFirstSignedChannel432

theorem actualOldNativeGroupSourceFace432 (cut:Paper.Lattice N)(U:Paper.GaugeField N)
    (x:Site N.val)(i j:Fin 4):
    plaquetteGroup (sourceConfig N cut U) x i j=
      sourceLink (Paper.plaquette U (siteEquiv N cut x) i j):=by
  let e:=HeldHaar.ownerSourceMulEquiv
  change plaquetteGroup (sourceConfig N cut U) x i j=e (Paper.plaquette U (siteEquiv N cut x) i j)
  simp only [plaquetteGroup,Paper.plaquette,sourceConfig,advance_equal]
  simp only [← e.map_inv,← e.map_mul,mul_inv_rev,mul_assoc]

theorem actualOldNativeRegisteredGroupChordSigned432
    (cut:Paper.Lattice N)(h:H)(U:Config N.val)(f:RegisteredFace N.val):
    chord (plaquetteGroup (actualOldOrdinarySignedNativeField432 N cut U h)
      f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))=
    chord (plaquetteGroup U (actualOldSignedNativeFace432 cut h f).1
      (orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 0)
      (orderedFaceAxis (actualOldSignedNativeFace432 cut h f).2 1)):=by
  unfold actualOldOrdinarySignedNativeField432
  rw [actualOldNativeGroupSourceFace432,actualOldSignedPhysicalRegisteredFaceChord432]
  rw [←actualOldNativeGroupSourceFace432,actualNativeFieldToPaper_reindex]

/-- Exact registered physical Input chord receipt for one moving
held raw X_h and reference physical identity X_0. The geometry
fields are the literal registered row labels, and the same coarse
field is actually signed-pulled before raw evaluation. -/
theorem actualOldRegisteredInputSignedChord432
    {n:ℕ}[NeZero n]{F B K:Type}
    (X0 Xh:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (cut:Paper.Lattice N)(h:H)
    (hX0:∀q,X0.cx q=q.1 ∧ X0.cμ q=orderedFaceAxis q.2 0 ∧ X0.cν q=orderedFaceAxis q.2 1)
    (hXh:∀q,Xh.cx q=q.1 ∧ Xh.cμ q=orderedFaceAxis q.2 0 ∧ Xh.cν q=orderedFaceAxis q.2 1)
    (hV:Xh.V=actualOldOrdinarySignedNativeField432 N cut X0.V h)(f:RegisteredFace N.val):
    chord (Xh.coarseGroup f)=chord (X0.coarseGroup (actualOldSignedNativeFace432 cut h f)):=by
  obtain ⟨hx,hi,hj⟩:=hXh f
  obtain ⟨hx0,hi0,hj0⟩:=hX0 (actualOldSignedNativeFace432 cut h f)
  unfold Input.coarseGroup
  rw [hx,hi,hj,hx0,hi0,hj0,hV]
  exact actualOldNativeRegisteredGroupChordSigned432 cut h X0.V f

/-- Actual all-H owner magnitude on the same physical registered
rows, no independently supplied chart chord equality. -/
theorem actualOldRegisteredInputSignedOwnerMagnitude432
    {n:ℕ}[NeZero n]{F B K:Type}[Fintype F][Fintype B][Fintype K]
    [DecidableEq F][DecidableEq B]
    (X0 Xh:Input (n:=n)(m:=N.val)(F:=F)(B:=B)(C:=RegisteredFace N.val)(K:=K))
    (Sf:Finset F)(Sn:Finset B)(Bad:Finset (XuGap.ActualGeneratedSeedGeometry851.NativeSite N.val))
    (hBad:Bad=XuGap.ActualOutputBadMagnitudeCoverage851.actualOutputBadSites X0)
    (sites:XuGap.ActualChosenSeedSector851.actualChosenSeeds Sf Sn Bad→
      Finset (XuGap.ActualGeneratedSeedGeometry851.NativeSite N.val))
    (hFlag:∀s:XuGap.ActualChosenSeedSector851.actualChosenSeeds Sf Sn Bad,
      ∀x:XuGap.ActualGeneratedSeedGeometry851.NativeSite N.val,
      s.val=Sum.inr (Sum.inr x)→sites s={x})
    (hX0:∀q,X0.cx q=q.1 ∧ X0.cμ q=orderedFaceAxis q.2 0 ∧ X0.cν q=orderedFaceAxis q.2 1)
    (hXh:∀q,Xh.cx q=q.1 ∧ Xh.cμ q=orderedFaceAxis q.2 0 ∧ Xh.cν q=orderedFaceAxis q.2 1)
    (r:ℝ)(hr:1≤r)(C0:XuGap.NativeSchwartz.originalFullSeedComponent851 sites r)
    (cut:Paper.Lattice N)(h:H)(ht:Xh.tc=X0.tc)
    (hV:Xh.V=actualOldOrdinarySignedNativeField432 N cut X0.V h):
    XuGap.ActualInnerUnionMagnitude851.ownedFlaggedMagnitude Xh
      (XuGap.ActualInnerUnionReserve851.actualInnerUnionMask sites r C0)
      (fun f=>actualOldSignedCoarseAnchor432 cut h f.1)=
    XuGap.ActualInnerUnionMagnitude851.ownedFlaggedMagnitude X0
      (XuGap.ActualInnerUnionReserve851.actualInnerUnionMask sites r C0)
      (fun f=>XuGap.ActualGeneratedSeedGeometry851.toNativeSite f.1):=
  actualOldSignedOwnedFlaggedMagnitude432 X0 Xh Sf Sn Bad hBad sites hFlag hX0 r hr C0 cut h ht
    (actualOldRegisteredInputSignedChord432 X0 Xh cut h hX0 hXh hV)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredGroupChordSigned432
