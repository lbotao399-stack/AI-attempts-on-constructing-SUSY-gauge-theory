import ActualOldNativeConstructedFlatMatrixRebound432
import ActualFirstRecordRootedBondReadBoundRebound432
import ActualOldNativeDirectFaceReadCoreRebound432

/-! Actual constructed flat row support from literal read
geometry and original active mask, independent of numerical
values. Every unit-column response outside the true stored
link roster is exactly zero. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RT"=>ActualOldIdentityInputRow432 N M H
local instance : DecidableEq Col:=Classical.decEq _
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree

theorem actualOldNativeActiveGaugeColorSingleOutside432
    (g:Site N.val→SU2)(c:Fin 3)(q:Col)(e:Link N.val)(he:e≠q.1):
    actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c (Pi.single q 1) e=0:=by
  rw [actualOldNativeActiveGaugeColorLinearApply432]
  unfold actualOldNativeActiveColorCochain432 actualOldLocalGaugeRotateVector432
  have hz:∀b:Fin 3,(Pi.single q (1:ℝ):Col→ℝ) (e,b)=0:=by
    intro b
    have hh:(e,b)≠q:=fun h=>he (congrArg Prod.fst h)
    simp [Pi.single_apply,hh]
  simp [hz]

theorem actualOldNativeActiveGaugeColorSingleInactive432
    (g:Site N.val→SU2)(c:Fin 3)(q:Col)(hq:q∉(Win).active):
    actualOldNativeActiveGaugeColorLinear432 N M L sites r tree g c (Pi.single q 1)=0:=by
  funext e
  by_cases h:e=q.1
  · subst e
    rw [actualOldNativeActiveGaugeColorLinearApply432]
    unfold actualOldNativeActiveColorCochain432
    have hn:(q.1,c)∉(Win).active:=by
      intro he
      exact hq (actualOldNativeActiveColorComplete432 N M L sites r tree q.1 c q.2 he)
    simp [hn]
  · exact actualOldNativeActiveGaugeColorSingleOutside432 N M L sites r tree g c q e h

theorem actualOldNativeCurlZeroOutsidePhysicalFace432
    (f:RegisteredFace N.val)(a:Cochain N.val)
    (h:∀e∈actualOldOrdinaryFacePotential432 f,a e=0):
    curl a f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=0:=by
  let x:=f.1
  let j:=orderedFaceAxis f.2 0
  let k:=orderedFaceAxis f.2 1
  have hp:actualOldOrdinaryFacePotential432 f=({(x,j),(advance x j,k),(advance x k,j),(x,k)}:Finset (Link N.val)):=by
    unfold actualOldOrdinaryFacePotential432 nativeSelectedFaceRoute
    change (routeStoredLinks x [.inl j,.inl k,.inr j,.inr k]).toFinset=_
    simp only [routeStoredLinks,routeStoredLink,stepEnd,List.toFinset_cons,List.toFinset_nil]
    rw [advance_comm x j k,retreat_advance,retreat_advance]
    ext e; simp
  rw [hp] at h
  have h1:=h (x,j) (by simp)
  have h2:=h (advance x j,k) (by simp)
  have h3:=h (advance x k,j) (by simp)
  have h4:=h (x,k) (by simp)
  change a (x,j)+a (advance x j,k)-a (advance x k,j)-a (x,k)=0
  rw [h1,h2,h3,h4]
  ring

theorem actualOldNativeRecordRootedZeroOutsideReads432
    (hL:0<L)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(a:Cochain N.val)
    (h:∀e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis,a e=0):
    actualFirstRecordRootedBondLinear432 D a=0:=by
  have hz:=actualFirstRecordRootedBondReadBound432 hL D a 0 (by norm_num)
    (fun e he=>by simp [h e he])
  simpa using hz

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeActiveGaugeColorSingleInactive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCurlZeroOutsidePhysicalFace432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRecordRootedZeroOutsideReads432
