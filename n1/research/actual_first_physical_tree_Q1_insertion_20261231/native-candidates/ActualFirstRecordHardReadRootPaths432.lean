import ActualFirstRecordMIDReadRootPaths432
import ActualFirstPhysicalReadCoverPrefix432

/-! Every literal candidate hard-fine read of actual first protected
reference predictor has a true physical signed prefix from the
actual left odd hard root. Native complete MID read prefix lifted
by the original two-link embedding; second half adds one step.
This constructs the common physical cover certificate, not an
arbitrary geometric replacement for actual read labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

/-- Native-to-physical site equivalence at the actual MID cut.
Same proof as hard raw site reindex, at arbitrary positive side. -/
theorem actualReferenceNativeSiteStep432 (cut:Paper.Lattice N)(x:Site N.val)(s:Step):
    siteEquiv N cut (stepEnd x s)=actualOccupiedPaperEnd (siteEquiv N cut x) s:=by
  rcases s with i|i
  · exact advance_equal N cut x i
  · change siteEquiv N cut (retreat x i)=siteEquiv N cut x-Paper.unitStep i
    have h:=advance_equal N cut (retreat x i) i
    rw [advance_retreat] at h
    rw [h]
    abel

theorem actualReferenceNativeSiteRoute432 (cut:Paper.Lattice N)(x:Site N.val)(p:List Step):
    siteEquiv N cut (endSigned x p)=actualOccupiedPaperRouteEnd (siteEquiv N cut x) p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,actualOccupiedPaperRouteEnd]
    rw [ih,actualReferenceNativeSiteStep432]

theorem actualReferencePhysicalRouteAppend432 {K:ℕ+}(x:Paper.Lattice K)(p q:List Step):
    actualOccupiedPaperRouteEnd x (p++q)=
      actualOccupiedPaperRouteEnd (actualOccupiedPaperRouteEnd x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>simp only [List.cons_append,actualOccupiedPaperRouteEnd,ih]

/-- Actual odd hard image of the record's true left MID root. -/
def actualFirstRecordRawHardRoot432 (cutN:Paper.Lattice N)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J):Paper.Lattice (N*2):=
  Paper.fineSite (siteEquiv N cutN D.rootL)

/-- Literal physical hard potential membership gives an actual native
MID read and one of its two real half-links; the complete test/read
union from B1 is retained exactly. -/
theorem actualFirstReferenceHardReadMidWitness432 (cutN:Paper.Lattice N)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(l:FineLink N)
    (hl:l∈actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis):
    ∃e:Link N.val,e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis ∧
      (l=firstLink N (siteEquiv N cutN e.1,e.2) ∨
       l=secondLink N (siteEquiv N cutN e.1,e.2)):=by
  classical
  unfold actualFirstReferenceNoisePotential432 actualFirstPredictorFinePhysicalPotential432
    actualFirstNoiseFinePotential432 at hl
  obtain ⟨mid,hmid,hl⟩:=Finset.mem_biUnion.mp hl
  unfold actualFirstPredictorMidPhysicalReads432 at hmid
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hmid
  refine ⟨e,?_,?_⟩
  · exact he
  · simpa using hl

/-- Actual physical hard read start has a genuine ordered path
from the true odd hard left root, of length at most twice the
actual MID prefix cap plus one physical half-step. -/
theorem actualFirstRecordHardReadPrefix432 (cutN:Paper.Lattice N)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(l:FineLink N)
    (hl:l∈actualFirstReferenceNoisePotential432 N cutN D.rootL D.rootR D.lift L J D.axis):
    ∃p:List Step,p.length≤2*actualFirstRecordMIDReadPathCap432 D+1 ∧
      actualOccupiedPaperRouteEnd (actualFirstRecordRawHardRoot432 cutN D) p=l.1:=by
  obtain ⟨e,he,hhalf⟩:=actualFirstReferenceHardReadMidWitness432 cutN D l hl
  obtain ⟨q,hq,hend⟩:=actualFirstRecordCompleteMIDReadPrefix432 D e he
  have hm:actualOccupiedPaperRouteEnd (siteEquiv N cutN D.rootL) q=siteEquiv N cutN e.1:=by
    rw [←actualReferenceNativeSiteRoute432,hend]
  have hh:actualOccupiedPaperRouteEnd (actualFirstRecordRawHardRoot432 cutN D)
      (actualHardLiftRoute432 q)=Paper.fineSite (siteEquiv N cutN e.1):=by
    unfold actualFirstRecordRawHardRoot432
    rw [←actualHardFineSiteRoute432,hm]
  rcases hhalf with h1|h2
  · refine ⟨actualHardLiftRoute432 q,?_,?_⟩
    · rw [actualHardLiftRouteLength432]
      omega
    · rw [h1]
      exact hh
  · refine ⟨actualHardLiftRoute432 q++[.inl e.2],?_,?_⟩
    · rw [List.length_append,actualHardLiftRouteLength432]
      simp only [List.length_cons,List.length_nil]
      omega
    · rw [actualReferencePhysicalRouteAppend432,hh,h2]
      rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstReferenceHardReadMidWitness432
#print axioms Step17Source.Occupied.Marked.actualFirstRecordHardReadPrefix432
