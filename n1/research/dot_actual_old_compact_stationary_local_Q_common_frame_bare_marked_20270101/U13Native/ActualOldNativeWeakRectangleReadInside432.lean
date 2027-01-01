import ActualOldNativeWeakRectangleGauge432

/-! Every actual suffix read of the original axial one-edge
slide belongs to the same genuine lifted rectangle. The
proof uses the ordered prefix occurrence, not shortest routes,
and actual finite coordinate digits. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualU1GaugeAdmissionU01
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualOldNativePositiveReadPrefix432(x:Site n)(p:List (Fin 4))(e:Link n)
    (he:e∈actualRouteReads x (p.map Sum.inl)):
    ∃v w:List (Fin 4),p=v++w ∧ endSigned x (v.map Sum.inl)=e.1:=by
  induction p generalizing x with
  | nil=>simp [actualRouteReads] at he
  | cons i p ih=>
    simp only [List.map_cons,actualRouteReads,List.mem_cons] at he
    rcases he with he|he
    · subst e
      exact ⟨[],i::p,rfl,rfl⟩
    · obtain ⟨v,w,hvw,hend⟩:=ih (advance x i) he
      exact ⟨i::v,w,by simp [hvw],by simpa [endSigned,stepEnd] using hend⟩

theorem actualOldNativeWeakRectangleCountPos432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(i:Fin 4):
    (actualOldNativeWeakRectangleRoute432 P a).count (.inl i)=(a i).val:=by
  unfold actualOldNativeWeakRectangleRoute432 canonicalRoute
  fin_cases i <;> simp [actualOldNativeWeakAxisRouteNat432,List.count_append,stepCount_replicate]

theorem actualOldNativeWeakRectangleCountNeg432(P:ℕ)(a:ActualOldNativeWeakRectangleDigits432 P)(i:Fin 4):
    (actualOldNativeWeakRectangleRoute432 P a).count (.inr i)=0:=by
  unfold actualOldNativeWeakRectangleRoute432 canonicalRoute
  simp [actualOldNativeWeakAxisRouteNat432,List.count_append,stepCount_replicate]

theorem actualOldNativeWeakRectangleReadInside432(P:ℕ)(root:Site n)(a:ActualOldNativeWeakRectangleDigits432 P)
    (j:Fin 4)(e:Link n)
    (he:e∈actualRouteReads (endSigned root (actualOldNativeWeakAxialPrefix432 P a j))
      ((actualOldNativeWeakAxialSuffix432 P a j).map Sum.inl)):
    ∃b:ActualOldNativeWeakRectangleDigits432 P,actualOldNativeWeakRectangleSite432 P root b=e.1:=by
  let p0:=actualOldNativeWeakAxialPrefix432 P a j
  let p:=actualOldNativeWeakAxialSuffix432 P a j
  obtain ⟨v,w,hvw,hend⟩:=actualOldNativePositiveReadPrefix432 (endSigned root p0) p e he
  let u:=p0++v.map Sum.inl
  have hFull:actualOldNativeWeakRectangleRoute432 P a=u++w.map Sum.inl:=by
    rw [actualOldNativeWeakAxialRouteSplit432 P a j]
    change p0++p.map Sum.inl=u++w.map Sum.inl
    rw [hvw]
    simp [u,List.map_append,List.append_assoc]
  have hc(i:Fin 4):(u.count (.inl i))≤(a i).val:=by
    have h:=actualOldNativeWeakRectangleCountPos432 P a i
    rw [hFull,List.count_append] at h
    omega
  have hn(i:Fin 4):u.count (.inr i)=0:=by
    have h:=actualOldNativeWeakRectangleCountNeg432 P a i
    rw [hFull,List.count_append] at h
    omega
  let b:ActualOldNativeWeakRectangleDigits432 P:=fun i=>⟨u.count (.inl i),by have h:=hc i;omega⟩
  refine ⟨b,?_⟩
  have heu:endSigned root u=e.1:=by simpa [u,endSigned_append] using hend
  rw [←heu]
  apply actualOldNativeWeakSiteCoordInj432
  intro i
  simp only [actualOldNativeWeakRectangleSite432,actualOldNativeWeakRectangleRoute432,
    actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net]
  have hb:(b i).val=(u.count (.inl i)):=rfl
  simp [hb,signedNet,hn]

theorem actualOldNativeWeakRectangleGaugeFromActualPlaquettes432(P:ℕ)(hP:P<n)
    (root:Site n)(U:Config n)(a:ActualOldNativeWeakRectangleDigits432 P)(j:Fin 4)(hj:(a j).val<P)
    (T:ℝ)(hT:0≤T)
    (hPlaquette:∀b:ActualOldNativeWeakRectangleDigits432 P,∀i k:Fin 4,
      chord (plaquetteGroup U (actualOldNativeWeakRectangleSite432 P root b) i k)≤T):
    chord (actualOldLocalGaugeField432 (actualOldNativeWeakRectangleGauge432 P root U) U
      (actualOldNativeWeakRectangleSite432 P root a,j))≤6*T*P:=by
  apply actualOldNativeWeakRectangleGaugeEdge432 P hP root U a j hj T hT
  intro e he i
  obtain ⟨b,hb⟩:=actualOldNativeWeakRectangleReadInside432 P root a j e he
  rw [←hb]
  exact hPlaquette b j i

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeWeakRectangleGaugeFromActualPlaquettes432
