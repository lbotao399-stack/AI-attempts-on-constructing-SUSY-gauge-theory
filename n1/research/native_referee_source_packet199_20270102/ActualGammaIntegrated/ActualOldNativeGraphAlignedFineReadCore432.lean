import OriginalActualRepairScheduleLocalReads851
import ActualOldNativePhysicalTokenClosureMem432
import ActualOldNativeHeldPairCore432
namespace XuGap.ActualRepairedGaugeFrame851
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {n:ℕ}[NeZero n]
def gaugeFrame (g:Site n→SU2)(U:Config n):Config n:=
  fun e=>g e.1 * U e * (g (advance e.1 e.2))⁻¹
end
end XuGap.ActualRepairedGaugeFrame851
namespace XuGap.ActualRepairClippedField851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
noncomputable section
variable {n:ℕ}[NeZero n]
def clippedField (V R:Config n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  fun l=>compactClip (V l*(R l)⁻¹) d0 χ * R l
end
end XuGap.ActualRepairClippedField851
namespace XuGap.ActualReplicaPlaquette851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaParent851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
def centeredReplica (L:ℕ)(U:Config m):Config n:=
  fun e=>if crosses L e.1 e.2 then U (physicalParent L e.1,e.2) else 1
end
end XuGap.ActualReplicaPlaquette851

namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceGenerated851
  XuGap.ActualRepairScheduleLocalReads851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairClippedField851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Cell:Type}
def actualOldNativeGraphScheduledReference432
    (V:Config n)(g:Site n→SU2)(CF:CellComplex (n:=n) (Cell:=Cell))
    (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ):Config n:=
  gaugeFrame g (generatedReference CF (gaugeFrame (fun x=>(g x)⁻¹) V) a R rank net K)

theorem actualOldNativeGraphScheduledReferenceReadEq432
    (V V':Config n)(g:Site n→SU2)(CF:CellComplex (n:=n) (Cell:=Cell))
    (a:ℝ)(R:ℕ→ℝ)(rank:Cell→ℕ)(net:Cell→List (Site n→SU2))(K:ℕ)(e:Link n)
    (h:∀l∈CF.closure (CF.owns e),V l=V' l):
    actualOldNativeGraphScheduledReference432 V g CF a R rank net K e=
    actualOldNativeGraphScheduledReference432 V' g CF a R rank net K e:=by
  unfold actualOldNativeGraphScheduledReference432
  change g e.1*generatedReference CF (gaugeFrame (fun x=>(g x)⁻¹) V) a R rank net K e*
    (g (advance e.1 e.2))⁻¹=_
  rw [generatedReferenceLocalAt CF (gaugeFrame (fun x=>(g x)⁻¹) V)
    (gaugeFrame (fun x=>(g x)⁻¹) V') a R rank net K e]
  · rfl
  · intro l hl
    simp [gaugeFrame,h l hl]

def actualOldNativeGraphAlignedFine432 (L:ℕ)(Ustar:Config m)(V Vs:Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame (fun x=>(signedTransport V (F.root x) (F.route x))⁻¹)
    (clippedField (gaugeFrame (fun x=>((signedTransport Vs (F.root x) (F.route x))⁻¹)⁻¹) Vs)
      (centeredReplica L Ustar) d0 χ)

theorem actualOldNativeGraphAlignedFineReadEq432
    (L:ℕ)(U U':Config m)(V V' Vs Vs':Config n)
    (F:ActualAuxiliaryForestPaths n)(d0:ℝ)(χ:ℝ→ℝ)(e:Link n)
    (hV:∀l∈actualOldColumnRawReads432 F e,V l=V' l)
    (hVs:∀l∈actualOldColumnRawReads432 F e,Vs l=Vs' l)
    (hU:crosses L e.1 e.2→U (physicalParent L e.1,e.2)=U' (physicalParent L e.1,e.2)):
    actualOldNativeGraphAlignedFine432 L U V Vs F d0 χ e=
    actualOldNativeGraphAlignedFine432 L U' V' Vs' F d0 χ e:=by
  have ht:∀l∈actualRouteReads (F.root e.1) (F.route e.1),l∈actualOldColumnRawReads432 F e:=by
    intro l hl
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hl))
  have hh:∀l∈actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)),l∈actualOldColumnRawReads432 F e:=by
    intro l hl
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hl))
  have h1:=actualTransportReads V V' (F.root e.1) (F.route e.1) (fun l hl=>hV l (ht l hl))
  have h2:=actualTransportReads V V' (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)) (fun l hl=>hV l (hh l hl))
  have h3:=actualTransportReads Vs Vs' (F.root e.1) (F.route e.1) (fun l hl=>hVs l (ht l hl))
  have h4:=actualTransportReads Vs Vs' (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2)) (fun l hl=>hVs l (hh l hl))
  have he:Vs e=Vs' e:=hVs e (Finset.mem_insert_self _ _)
  have hrep:(centeredReplica L U:Config n) e=(centeredReplica L U':Config n) e:=by
    by_cases hx:crosses L e.1 e.2
    · simp [centeredReplica,hx,hU hx]
    · simp [centeredReplica,hx]
  simp only [actualOldNativeGraphAlignedFine432,gaugeFrame,clippedField,h1,h2,h3,h4,he,hrep]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGraphScheduledReferenceReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGraphAlignedFineReadEq432
