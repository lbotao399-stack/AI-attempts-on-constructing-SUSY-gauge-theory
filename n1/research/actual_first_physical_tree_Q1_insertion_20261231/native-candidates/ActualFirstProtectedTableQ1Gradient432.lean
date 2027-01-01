import ActualFirstUncutStationaryFromProtectedTable432
import ActualFirstRecordRootedBondFlatResponse432
import ActualFirstUncutHardMidGradientRebind432
import ActualFirstUncutReferenceRowLower432
import ActualFirstRawHardStationaryTree432

/-! Actual first reference Q1 gradient at true physical final roots:
raw hard two-link telescope, exact centered-native MID conversion,
literal per-bond protected table and original rootedBond gradient.
The single named receipt is analytic K1=its actual rootedBond first
jet (§5 of the uncut source), not an arbitrary gradient theorem. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

/-- Scalar at each actual native MID root equals physical hard-fine
phi at the true odd hard image, before any new centered shift. -/
def actualFirstNativeMIDRootPotential432 (cutN:Paper.Lattice N)
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ)(c:Fin 3)(x:Site N.val):ℝ:=
  φ (Paper.fineSite (siteEquiv N cutN x)) c

/-- Exact centered-native conversion of the hard gradient. The
physical center shift cancels, leaving the literal hard image of
native MID points and their true signed root differences. -/
theorem actualFirstTableReferenceMidGradient432
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ)(c:Fin 3)(e:Link N.val):
    actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432
      (actualPhysicalGradient432 φ) (e,c)=
      gradient (actualFirstNativeMIDRootPotential432 cutN φ c) e:=by
  unfold actualFirstTableStationaryMid1_432
  rw [actualFirstStationarySignedReference432,actualFirstHardMid1_read432,
    actualFirstHardMidLinear_gradient432]
  unfold actualOrdinaryNativeStationaryPotential actualPhysicalGradient432 gradient
    actualFirstNativeMIDRootPotential432 actualHardRootPotential432
  have hx:actualStationaryNativeCenterEquiv N step.L cutN e.1+
      actualCenteredFineShift N step.L cutN=siteEquiv N cutN e.1:=by
    simp [actualStationaryNativeCenterEquiv] <;> abel
  have hy:actualStationaryNativeCenterEquiv N step.L cutN e.1+
      Paper.unitStep e.2+actualCenteredFineShift N step.L cutN=
      siteEquiv N cutN (advance e.1 e.2):=by
    rw [advance_equal,add_right_comm,hx]
  rw [hx,hy]

/-- Actual numerical K1 from this very protected record equals the
original rootedBond first coefficient. This receipt is exactly the
actual finite-pair objective/H0/normalized tangent identity §5;
no arbitrary linear-coefficient or gauge-equivalence assertion. -/
def ActualFirstReferenceK1RootedReceipt432 :Prop:=
  ∀A:FirstStationaryPotential (N*2),∀e:Paper.Lattice M×Fin 4,∀c:Fin 3,
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 A (e,c)=
      actualFirstRecordRootedBondLinear432
        (T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut e))
        (fun q=>actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 A (q,c))

/-- Actual raw hard physical final root from left native reference
bond member, with the same center map and true odd hard image. -/
theorem actualFirstReferenceBondRootLeft432 (e:Paper.Lattice M×Fin 4):
    Paper.fineSite (siteEquiv N cutN
      (T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut e)).rootL)=
      actualFirstRawHardCoarseRoot432 step.L cutN e.1:=by
  let b:=actualFirstStationaryNativeBond432 cutOut e
  change Paper.fineSite (siteEquiv N cutN (T.data actualFirstStationaryReferenceChannel432 b).rootL)=_
  rw [T.rootL]
  have h:=actualCenteredRootFromNative N M step.L step.hL hNM cutN cutOut b.1
  have hb:siteEquiv M cutOut b.1=e.1+actualCenteredCoarseShift M cutOut:=by
    simp [b,actualFirstStationaryNativeBond432]
  rw [hb] at h
  simp [actualCenteredFineCoord,actualCenteredCoarseCoord] at h
  unfold actualFirstRawHardCoarseRoot432
  congr 1
  exact (sub_eq_iff_eq_add.mp h)

/-- The right root is the true advance of the native coarse bond,
not a second independently selected endpoint patch. -/
theorem actualFirstReferenceBondRootRight432 (e:Paper.Lattice M×Fin 4):
    Paper.fineSite (siteEquiv N cutN
      (T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut e)).rootR)=
      actualFirstRawHardCoarseRoot432 step.L cutN (e.1+Paper.unitStep e.2):=by
  let b:=actualFirstStationaryNativeBond432 cutOut e
  change Paper.fineSite (siteEquiv N cutN (T.data actualFirstStationaryReferenceChannel432 b).rootR)=_
  rw [T.rootR]
  have h:=actualCenteredRootFromNative N M step.L step.hL hNM cutN cutOut (advance b.1 b.2)
  have hb:siteEquiv M cutOut (advance b.1 b.2)=
      (e.1+Paper.unitStep e.2)+actualCenteredCoarseShift M cutOut:=by
    rw [advance_equal]
    change (siteEquiv M cutOut ((siteEquiv M cutOut).symm (e.1+actualCenteredCoarseShift M cutOut)))+
      Paper.unitStep e.2=_
    rw [Equiv.apply_symm_apply]
    abel
  rw [hb] at h
  simp [actualCenteredFineCoord,actualCenteredCoarseCoord] at h
  unfold actualFirstRawHardCoarseRoot432
  congr 1
  exact (sub_eq_iff_eq_add.mp h)

/-- THE actual reference Q1 gradient response on raw hard-fine
physical link coordinates: both actual final roots. This is the
rooted source needed by the first hard tree local gradient proof.
Only the explicitly actual analytic coefficient receipt remains. -/
theorem actualFirstTableReferenceQ1Gradient432
    (hK:ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T)
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ)(e:Paper.Lattice M×Fin 4)(c:Fin 3):
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 (actualPhysicalGradient432 φ) (e,c)=
      φ (actualFirstRawHardCoarseRoot432 step.L cutN (e.1+Paper.unitStep e.2)) c-
      φ (actualFirstRawHardCoarseRoot432 step.L cutN e.1) c:=by
  rw [hK]
  have hh:(fun q=>actualFirstTableStationaryMid1_432 step cutN
      actualFirstStationaryReferenceChannel432 (actualPhysicalGradient432 φ) (q,c))=
      gradient (actualFirstNativeMIDRootPotential432 cutN φ c):=by
    funext q
    exact actualFirstTableReferenceMidGradient432 step cutN φ c q
  rw [hh,actualFirstRecordRootedBondGradient432 step.hL]
  unfold actualFirstNativeMIDRootPotential432
  rw [actualFirstReferenceBondRootRight432 step hNM cutN cutOut Ucopy T e,
      actualFirstReferenceBondRootLeft432 step hNM cutN cutOut Ucopy T e]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstTableReferenceMidGradient432
#print axioms Step17Source.Occupied.Marked.actualFirstTableReferenceQ1Gradient432
