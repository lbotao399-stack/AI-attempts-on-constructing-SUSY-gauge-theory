import ActualOldNativeCommonWeakParentReadRadius432
import ActualOldNativeCommonRectangleGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualReplicaParent851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeCommonParentReadFromAnchor432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (center:Site m)(x:Site n)(p:List Step)(D₀ D:ℕ)(z:LiftVector)
    (hz:∀i,toNativeSite center i+(z i:ZMod m)=nativeCenteredParent (m:=m) L x i)
    (hZ:∀i,|z i|≤(D₀:ℤ))(hD:D₀+p.length/L+1≤D)
    (e:Link n)(he:e∈actualRouteReads x p):
    ∃d:LiftVector,(∀i,toNativeSite center i+(d i:ZMod m)=toNativeSite (physicalParent (m:=m) L e.1) i) ∧
      (∀i,|d i|≤(D:ℤ)):=by
  obtain ⟨d,hd,h⟩:=actualOldNativeCommonWeakParentReadRadius432 L hL hn x p e he
  refine ⟨fun i=>z i+d i,?_,?_⟩
  · intro i
    rw [Int.cast_add,←add_assoc,hz,hd]
    unfold physicalParent
    change nativeCenteredParent (m:=m) L e.1 i=actualOldNativeCoord432 (fromNativeSite (nativeCenteredParent (m:=m) L e.1)) i
    exact (fromNativeSiteCoord _ _).symm
  · intro i
    exact (abs_add_le _ _).trans ((add_le_add (hZ i) (h i)).trans (by exact_mod_cast (show D₀+(p.length/L+1)≤D by omega)))
theorem actualOldNativeCommonRectangleGaugePathReads432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (D:ℕ)(hM:2*D+1<m)(center:Site m)(V:Config m)(T:ℝ)(hT:0≤T)
    (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 (2*D+1),∀i k:Fin 4,
      chord (plaquetteGroup V (actualOldNativeWeakRectangleSite432 (2*D+1)
       (actualOldNativeCommonRectangleLower432 D center) b) i k)≤T)
    (x:Site n)(p:List Step)(D₀:ℕ)(z:LiftVector)
    (hz:∀i,toNativeSite center i+(z i:ZMod m)=nativeCenteredParent (m:=m) L x i)
    (hZ:∀i,|z i|≤(D₀:ℤ))(hD:D₀+p.length/L+1≤D):
    ∀ e∈actualRouteReads x p,crosses L e.1 e.2→
      chord (gaugeFrame (fun y=>(actualOldNativeCommonRectangleGauge432 D center V y)⁻¹) V
         (physicalParent (m:=m) L e.1,e.2))≤6*T*(2*D+1):=by
  intro e he _
  obtain ⟨d,hd,h⟩:=actualOldNativeCommonParentReadFromAnchor432 L hL hn center x p D₀ D z hz hZ hD e he
  exact actualOldNativeCommonRectangleGaugeRead432 D hM center V T hT hPlaquette _ e.2 d hd h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonParentReadFromAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCommonRectangleGaugePathReads432
