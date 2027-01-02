import ActualOldNativeLocalGaugedPairReadChord432
import ActualOldNativeCommonRectangleGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
variable {n m:ℕ}[NeZero n][NeZero m]
def actualOldNativeLocalPrimitiveReadAnchor432(L:ℕ)(e:ActualOldNativeLocalPrimitiveRead432 n m):Site m:=
  match e with
  | .inl e=>physicalParent (m:=m) L e.1
  | .inr (.inl e)=>physicalParent (m:=m) L e.1
  | .inr (.inr e)=>e.1
namespace ActualOldNativeAlignedScheduledRepair432
variable {FineCell CoarseCell:Type}(R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem actualOldNativeLocalRectangleGaugedReads432(U:Config n)(S:Finset (ActualOldNativeLocalPrimitiveRead432 n m))
    (D:ℕ)(hM:2*D+1<m)(center:Site m)(T:ℝ)(hT:0≤T)(hd:0≤R.d0)
    (hχ:∀s,0≤R.χ s∧R.χ s≤1)
    (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 (2*D+1),∀i k:Fin 4,
      chord (plaquetteGroup (R.pair U).Ustar (actualOldNativeWeakRectangleSite432 (2*D+1)
       (actualOldNativeCommonRectangleLower432 D center) b) i k)≤T)
    (hCover:∀e∈S,∃d:LiftVector,
      (∀i,toNativeSite center i+(d i:ZMod m)=toNativeSite (actualOldNativeLocalPrimitiveReadAnchor432 R.L e) i)∧
      ∀i,|d i|≤(D:ℤ)):
    let g:=actualOldNativeCommonRectangleGauge432 D center (R.pair U).Ustar
    let f:=fun x=>(R.pureRawFrame432 U g x)⁻¹
    let k:=fun y=>(g y)⁻¹
    let p:=actualOldNativeJointGaugeHeldPair432 (R.pair U) f k
    (∀y,f (fineCenter R.L R.hL R.hNM y)=k y)∧
    (∀e∈S,actualOldNativeLocalPrimitiveChord432 p e≤2*R.d0+6*T*(2*D+1)):=by
  let g:=actualOldNativeCommonRectangleGauge432 D center (R.pair U).Ustar
  let δ:=6*T*(2*D+1)
  have hδ:0≤δ:=by dsimp [δ];positivity
  have hLocal(e:ActualOldNativeLocalPrimitiveRead432 n m)(he:e∈S)(i:Fin 4):
      chord (gaugeFrame (fun y=>(g y)⁻¹) (R.pair U).Ustar
        (actualOldNativeLocalPrimitiveReadAnchor432 R.L e,i))≤δ:=by
    obtain ⟨d,hd,hD⟩:=hCover e he
    exact actualOldNativeCommonRectangleGaugeRead432 D hM center (R.pair U).Ustar T hT hPlaquette _ i d hd hD
  have hX(e:Link n)(he:Sum.inl e∈S):crosses R.L e.1 e.2→
      chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ:=
    fun _=>hLocal (.inl e) he e.2
  have hF(e:Link n)(he:Sum.inr (Sum.inl e)∈S):crosses R.L e.1 e.2→
      chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ:=
    fun _=>hLocal (.inr (.inl e)) he e.2
  have hC(e:Link m)(he:Sum.inr (Sum.inr e)∈S):
      chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar e)≤δ:=hLocal (.inr (.inr e)) he e.2
  exact R.actualOldNativeLocalGaugedPairReadChord432 U g δ hδ hd hχ S hX hF hC
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.actualOldNativeLocalRectangleGaugedReads432

