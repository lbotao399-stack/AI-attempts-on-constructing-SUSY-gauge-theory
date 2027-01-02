import ActualOldNativeFirstW1CommonPureGaugeCap432
import ActualOldNativeFirstW1SmoothPurePointPrice432
import ActualOldNativeSmoothColumnFullPrice432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
 XuGap.ActualRepairedGaugeFrame851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
attribute [local instance] Classical.propDecidable
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem rawColumnSmoothPureFullPrice432{Read:Type}
 (U:Config n)(g:Site m→SU2)(δ:ℝ)(hδ:0≤δ)(hd:0≤R.d0)
 (hχ:∀s,0≤R.χ s∧R.χ s≤1)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ)(ha:0≤a)
 (x:ActualOldNativeSpinSite432 n)(y:ActualOldNativeSpinSite432 m)
 (hRow:∀j p,actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM x j p→
    ∀e∈actualRouteReads x.1 (actualOldNativeSmoothPathRoute432 R.L p),crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
 (hCol:∀i p,actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM i y p→
    ∀e∈actualRouteReads i.1 (actualOldNativeSmoothPathRoute432 R.L p),crosses R.L e.1 e.2→
   chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ)
 (c e:Fin 3):
 let S:=actualOldNativeSmoothColorColumn432 R.L R.hL R.hNM (R.pair U).Vcolumn cut readF a
 let Q:=actualOldNativeSmoothColorColumn432 R.L R.hL R.hNM (R.pureRawReference432 U g) cut readF a
 let D:=32*(2*R.d0+δ)*(R.L:ℝ)
 (∑j:ActualOldNativeSpinSite432 m,∑p:ActualOldNativeSmoothPathChoice432 R.L,‖S.coeff x j p c e-Q.coeff x j p c e‖*S.weight x j p)≤
   Real.exp (a*(16*R.L))*Real.sqrt R.L/(R.L:ℝ)^3*D ∧
 (∑i:ActualOldNativeSpinSite432 n,∑p:ActualOldNativeSmoothPathChoice432 R.L,‖S.coeff i y p c e-Q.coeff i y p c e‖*S.weight i y p)≤
   Real.exp (a*(16*R.L))*(R.L:ℝ)*Real.sqrt R.L*D:=by
 classical
 let L:=R.L
 let S:=actualOldNativeSmoothColorColumn432 R.L R.hL R.hNM (R.pair U).Vcolumn cut readF a
 let Q:=actualOldNativeSmoothColorColumn432 R.L R.hL R.hNM (R.pureRawReference432 U g) cut readF a
 let D:=32*(2*R.d0+δ)*(R.L:ℝ)
 let P:=((R.L:ℝ)*Real.sqrt R.L)/((R.L:ℝ)^16*24)*D*Real.exp (a*(16*R.L))
 have hP:0≤P:=by unfold P D;positivity
 have hLr:0<(R.L:ℝ):=by exact_mod_cast R.hL
 have hprice(i:ActualOldNativeSpinSite432 n)(j:ActualOldNativeSpinSite432 m)
    (p:ActualOldNativeSmoothPathChoice432 R.L)
    (h:actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM i j p→
       ∀e∈actualRouteReads i.1 (actualOldNativeSmoothPathRoute432 R.L p),crosses R.L e.1 e.2→
       chord (gaugeFrame (fun x=>(g x)⁻¹) (R.pair U).Ustar (physicalParent (m:=m) R.L e.1,e.2))≤δ):
    ‖S.coeff i j p c e-Q.coeff i j p c e‖*S.weight i j p≤
     if actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM i j p then P else 0:=by
   by_cases hh:actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM i j p
   · exact R.rawColumnSmoothPureOnePrice432 U g δ hδ hd hχ cut readF a ha i j p (h hh) c e
   · rw [if_neg hh]
     unfold actualOldNativeSmoothColumnHit432 at hh
     dsimp only [S,Q,actualOldNativeSmoothColorColumn432]
     rw [if_neg hh,if_neg hh]
     simp
 constructor
 · calc
    _=∑q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 R.L,
      ‖S.coeff x q.1 q.2 c e-Q.coeff x q.1 q.2 c e‖*S.weight x q.1 q.2:=by
      exact (Fintype.sum_prod_type (fun q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 R.L=>
       ‖S.coeff x q.1 q.2 c e-Q.coeff x q.1 q.2 c e‖*S.weight x q.1 q.2)).symm
    _≤∑q:ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 R.L,
      if actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM x q.1 q.2 then P else 0:=
      Finset.sum_le_sum (fun q _=>hprice x q.1 q.2 (hRow q.1 q.2))
    _=(((Finset.univ:Finset (ActualOldNativeSpinSite432 m×ActualOldNativeSmoothPathChoice432 R.L)).filter
       (fun q=>actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM x q.1 q.2)).card:ℝ)*P:=by
       rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _≤((R.L:ℝ)^12*24)*P:=mul_le_mul_of_nonneg_right
       (by exact_mod_cast actualOldNativeSmoothFineHitCard432 R.L R.hL R.hNM x) hP
    _=_:=by dsimp [P];field_simp [hLr.ne'] <;> ring
 · calc
    _=∑q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 R.L,
      ‖S.coeff q.1 y q.2 c e-Q.coeff q.1 y q.2 c e‖*S.weight q.1 y q.2:=by
      exact (Fintype.sum_prod_type (fun q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 R.L=>
       ‖S.coeff q.1 y q.2 c e-Q.coeff q.1 y q.2 c e‖*S.weight q.1 y q.2)).symm
    _≤∑q:ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 R.L,
      if actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM q.1 y q.2 then P else 0:=
      Finset.sum_le_sum (fun q _=>hprice q.1 y q.2 (hCol q.1 q.2))
    _=(((Finset.univ:Finset (ActualOldNativeSpinSite432 n×ActualOldNativeSmoothPathChoice432 R.L)).filter
       (fun q=>actualOldNativeSmoothColumnHit432 R.L R.hL R.hNM q.1 y q.2)).card:ℝ)*P:=by
       rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    _≤((R.L:ℝ)^16*24)*P:=mul_le_mul_of_nonneg_right
       (by exact_mod_cast actualOldNativeSmoothCoarseHitCard432 R.L R.hL R.hNM y) hP
    _=_:=by dsimp [P];field_simp [hLr.ne'] <;> ring
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.rawColumnSmoothPureFullPrice432
