import ActualOldOrdinaryStationaryRootedHits432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
def actualOldOrdinaryStationaryCochainMass432(A:Cochain N):ℝ:=∑e:Link N,|A e|
theorem actualOldOrdinaryStationaryCochainMassNonneg432(A:Cochain N):0≤actualOldOrdinaryStationaryCochainMass432 A:=by unfold actualOldOrdinaryStationaryCochainMass432;exact Finset.sum_nonneg (fun _ _=>abs_nonneg _)
theorem actualOldOrdinaryStationaryStoredCochainBound432(A:Cochain N)(e:Link N):|A e|≤actualOldOrdinaryStationaryCochainMass432 A:=by
  unfold actualOldOrdinaryStationaryCochainMass432
  exact Finset.single_le_sum (fun i _=>abs_nonneg (A i)) (Finset.mem_univ e)
theorem actualOldOrdinaryStationaryFourCurlBound432(A:Cochain N)(x:Site N)(i j:Fin 4):
    |curl A x i j|≤4*actualOldOrdinaryStationaryCochainMass432 A:=by
  let z:=A (x,i)
  let u:=A (advance x i,j)
  let v:=A (advance x j,i)
  let w:=A (x,j)
  let K:=actualOldOrdinaryStationaryCochainMass432 A
  have hz:|z|≤K:=actualOldOrdinaryStationaryStoredCochainBound432 A _
  have hu:|u|≤K:=actualOldOrdinaryStationaryStoredCochainBound432 A _
  have hv:|v|≤K:=actualOldOrdinaryStationaryStoredCochainBound432 A _
  have hw:|w|≤K:=actualOldOrdinaryStationaryStoredCochainBound432 A _
  have hsub(x y:ℝ):|x-y|≤|x|+|y|:=by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  change |z+u-v-w|≤4*K
  calc
    _≤|z+u-v|+|w|:=hsub _ _
    _≤(|z+u|+|v|)+|w|:=by linarith [hsub (z+u) v]
    _≤(|z|+|u|+|v|)+|w|:=by linarith [abs_add_le z u]
    _≤_:=by linarith
theorem actualOldOrdinaryStationarySignedPathCochainBound432(A:Cochain N)(x:Site N)(p:List Step):
    |sumSigned A x p|≤(p.length:ℝ)*actualOldOrdinaryStationaryCochainMass432 A:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>
    have h:|stepVal A x s|≤actualOldOrdinaryStationaryCochainMass432 A:=by
      cases s with
      | inl i=>exact actualOldOrdinaryStationaryStoredCochainBound432 A (x,i)
      | inr i=>simpa only [stepVal,abs_neg] using actualOldOrdinaryStationaryStoredCochainBound432 A (retreat x i,i)
    rw [sumSigned]
    calc
      _≤|stepVal A x s|+|sumSigned A (stepEnd x s) p|:=abs_add_le _ _
      _≤actualOldOrdinaryStationaryCochainMass432 A+(p.length:ℝ)*actualOldOrdinaryStationaryCochainMass432 A:=add_le_add h (ih (stepEnd x s))
      _=_:=by simp [Nat.cast_succ];ring
theorem actualOldOrdinaryStationaryFaceEvalWeight432(A:Cochain N)(x:Site N)(hs:List ActualOldOrdinaryStationaryFaceHit432)(a M:ℝ)(hM:0≤M)
    (hF:∀h∈hs,|curl A (endSigned x h.stem) h.i h.j|≤M*Real.exp (a*h.stem.length)):
    |(hs.map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum|≤M*actualOldOrdinaryStationaryFaceRosterWeight432 a hs:=by
  induction hs with
  | nil=>simp [actualOldOrdinaryStationaryFaceRosterWeight432]
  | cons h hs ih=>
    have h0:=hF h (by simp)
    have ht:=ih (fun h hh=>hF h (by simp [hh]))
    have hp:|actualOldOrdinaryStationaryFaceHitValue432 A x h|≤M*(|(h.sign:ℝ)| *Real.exp (a*h.stem.length)):=by
      unfold actualOldOrdinaryStationaryFaceHitValue432
      rw [abs_mul]
      calc
        _≤|(h.sign:ℝ)| * (M*Real.exp (a*h.stem.length)):=mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
        _=_:=by ring
    unfold actualOldOrdinaryStationaryFaceRosterWeight432 at ht ⊢
    simp only [List.map_cons,List.sum_cons]
    calc
      _≤|actualOldOrdinaryStationaryFaceHitValue432 A x h|+|(hs.map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum|:=abs_add_le _ _
      _≤_:=by rw [mul_add];exact add_le_add hp ht
theorem actualOldOrdinaryStationaryFaceEvalCochainBound432(A:Cochain N)(x:Site N)(hs:List ActualOldOrdinaryStationaryFaceHit432)(a:ℝ)(ha:0≤a):
    |(hs.map (actualOldOrdinaryStationaryFaceHitValue432 A x)).sum|≤(4*actualOldOrdinaryStationaryCochainMass432 A)*actualOldOrdinaryStationaryFaceRosterWeight432 a hs:=by
  have hK:=actualOldOrdinaryStationaryCochainMassNonneg432 A
  apply actualOldOrdinaryStationaryFaceEvalWeight432 A x hs a _ (by positivity)
  intro h hh
  calc
    _≤4*actualOldOrdinaryStationaryCochainMass432 A:=actualOldOrdinaryStationaryFourCurlBound432 A _ _ _
    _≤_:=by nth_rw 1 [←mul_one (4*actualOldOrdinaryStationaryCochainMass432 A)];exact mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryCochainMassNonneg432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryStoredCochainBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryFourCurlBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationarySignedPathCochainBound432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryFaceEvalWeight432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryFaceEvalCochainBound432
