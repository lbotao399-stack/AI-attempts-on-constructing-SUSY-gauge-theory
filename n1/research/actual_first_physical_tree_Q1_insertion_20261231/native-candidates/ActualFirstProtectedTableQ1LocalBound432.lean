import ActualFirstProtectedTableQ1Gradient432
import ActualFirstRecordRootedBondReadBound432

/-! Actual first reference Q1 local row price and exact subtraction,
from its same protected record and complete physical hard-half
potential, not a generic row norm. Actual K1/rootedBond analytic
receipt is the precise existing source obligation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
  (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
  (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)

/-- At the actual reference orientation, one native MID color
input is exactly the sum of the TWO original stored raw hard-fine
half-link values, with the common true physical cut. -/
theorem actualFirstTableReferenceMidHalfReads432 (A:FirstStationaryPotential (N*2))
    (e:Link N.val)(c:Fin 3):
    actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 A (e,c)=
      A (firstLink N (siteEquiv N cutN e.1,e.2),c)+
      A (secondLink N (siteEquiv N cutN e.1,e.2),c):=by
  unfold actualFirstTableStationaryMid1_432
  rw [actualFirstStationarySignedReference432]
  unfold actualOrdinaryNativeStationaryPotential actualFirstHardMid1_432
  have h:actualStationaryNativeCenterEquiv N step.L cutN e.1+
      actualCenteredFineShift N step.L cutN=siteEquiv N cutN e.1:=by
    simp [actualStationaryNativeCenterEquiv] <;> abel
  rw [h]
  rfl

/-- Same actual first source reference row subtracts exactly;
no linearization of an unrelated nonlinear or refitted Q. -/
theorem actualFirstTableReferenceQ1Sub432
    (hK:ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T)
    (A B:FirstStationaryPotential (N*2))(e:Paper.Lattice M×Fin 4)(c:Fin 3):
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 (A-B) (e,c)=
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 A (e,c)-
    actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 B (e,c):=by
  rw [hK (A-B) e c,hK A e c,hK B e c]
  have hm:(fun q=>actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 (A-B) (q,c))=
      (fun q=>actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 A (q,c))-
      (fun q=>actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 B (q,c)):=by
    funext q
    simp only [Pi.sub_apply,actualFirstTableReferenceMidHalfReads432]
    ring
  rw [hm]
  unfold actualFirstRecordRootedBondLinear432
  apply actualRootedBond_sub432

/-- True complete hard physical predictor argument set of the
actual reference per-bond table, including both endpoint all-order
patch tests and every ordered J-fold connector candidate. -/
def actualFirstTableReferenceHardPotential432 (e:Paper.Lattice M×Fin 4):Finset (FineLink N):=
  let D:=T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut e)
  actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift step.L step.J D.axis

/-- Actual reference Q1 per-bond positive row estimate from the
physical hard-half read cap. Full MID linear coefficient cap is
2δ (the actual two-link derivative), then original normalized
rooted mean 4K_pair+L. No global raw fine supremum. -/
theorem actualFirstTableReferenceQ1ReadBound432
    (hK:ActualFirstReferenceK1RootedReceipt432 step hNM cutN cutOut Ucopy T)
    (A:FirstStationaryPotential (N*2))(e:Paper.Lattice M×Fin 4)(c:Fin 3)
    (δ:ℝ)(hδ:0≤δ)
    (hread:∀q∈actualFirstTableReferenceHardPotential432 step hNM cutN cutOut Ucopy T e,
      ∀a,|A (q,a)|≤δ):
    let D:=T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut e)
    |actualFirstTableStationaryQ1_432 step hNM cutN cutOut Ucopy T
      actualFirstStationaryReferenceChannel432 A (e,c)|≤
      (4*(actualFirstRecordPairMax432 D:ℝ)+step.L)*(2*δ):=by
  let D:=T.data actualFirstStationaryReferenceChannel432 (actualFirstStationaryNativeBond432 cutOut e)
  let a:=fun q=>actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 A (q,c)
  have hmid:∀q∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis,
      |a q|≤2*δ:=by
    intro q hq
    let mid:CoarseLink N:=(siteEquiv N cutN q.1,q.2)
    have hm:mid∈actualFirstPredictorMidPhysicalReads432 N cutN D.rootL D.rootR D.lift
      (actualFirstReferenceConnectorReads432 N D.rootL step.L step.J D.axis):=by
      exact Finset.mem_image.mpr ⟨q,hq,rfl⟩
    have h1:=hread (firstLink N mid) (actualFirstNoisePotential_first432 N _ mid hm) c
    have h2:=hread (secondLink N mid) (actualFirstNoisePotential_second432 N _ mid hm) c
    change |actualFirstTableStationaryMid1_432 step cutN actualFirstStationaryReferenceChannel432 A (q,c)|≤2*δ
    rw [actualFirstTableReferenceMidHalfReads432]
    exact (abs_add_le _ _).trans (by linarith)
  rw [hK]
  exact actualFirstRecordRootedBondReadBound432 step.hL D a (2*δ) (by positivity) hmid

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstTableReferenceMidHalfReads432
#print axioms Step17Source.Occupied.Marked.actualFirstTableReferenceQ1Sub432
#print axioms Step17Source.Occupied.Marked.actualFirstTableReferenceQ1ReadBound432
