import ActualFirstNativeAffineStationaryForceUltra432

/-! Nonzero actual positive Wilson face strike entails true local lift
reach of its base from an actual nonzero one-link read. Negative source
terms keep their literal shifted stored origins. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativeAffineRetreatLift432(root:Site n)(d:LiftVector)(i:Fin 4):
    retreat (endSigned root (canonicalRoute d)) i=
     endSigned root (canonicalRoute (fun j=>d j-firstLiftedAxis432 i j)):=by
  have h:=actualFirstNativeAffineStep432 root (fun j=>d j-firstLiftedAxis432 i j) i
  have h':(fun j=>d j-firstLiftedAxis432 i j+firstLiftedAxis432 i j)=d:=by funext j;ring
  rw [h'] at h
  rw [←h,retreat_advance]

theorem actualFirstNativeAffineFineStrikeReach432(root:Site n)(R:ℕ)(A:Cochain n)
    (hA:∀e:Link n,A e≠0→∃d:LiftVector,(∀j,|d j|≤(R:ℤ)) ∧ e.1=endSigned root (canonicalRoute d))
    (x:Site n)(i j:Fin 4)(hx:curl A x i j≠0):
    ∃d:LiftVector,(∀k,|d k|≤((R+1:ℕ):ℤ)) ∧ x=endSigned root (canonicalRoute d):=by
  have hsub(y:Site n)(a k:Fin 4)(hy:A (advance y a,k)≠0):
      ∃d:LiftVector,(∀j,|d j|≤((R+1:ℕ):ℤ)) ∧ y=endSigned root (canonicalRoute d):=by
    obtain ⟨d,hd,he⟩:=hA _ hy
    let d':LiftVector:=fun j=>d j-firstLiftedAxis432 a j
    refine ⟨d',?_,?_⟩
    · intro j
      have h:=abs_le.mp (hd j)
      change |d j-firstLiftedAxis432 a j|≤_
      rw [abs_le]
      by_cases hj:j=a
      · subst j;simp [firstLiftedAxis432];omega
      · simp [firstLiftedAxis432,Pi.single_eq_of_ne hj];omega
    · change advance y a=endSigned root (canonicalRoute d) at he
      rw [←actualFirstNativeAffineRetreatLift432 root d a,←he,retreat_advance]
  have hbase(k:Fin 4)(ha:A (x,k)≠0):
      ∃d:LiftVector,(∀j,|d j|≤((R+1:ℕ):ℤ)) ∧ x=endSigned root (canonicalRoute d):=by
    obtain ⟨d,hd,he⟩:=hA _ ha
    exact ⟨d,fun j=>(hd j).trans (by omega),he⟩
  by_cases h0:A (x,i)≠0
  · exact hbase i h0
  by_cases h1:A (advance x i,j)≠0
  · exact hsub x i j h1
  by_cases h2:A (advance x j,i)≠0
  · exact hsub x j i h2
  by_cases h3:A (x,j)≠0
  · exact hbase j h3
  push_neg at h0 h1 h2 h3
  exact (hx (by simp [curl,h0,h1,h2,h3])).elim
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeAffineFineStrikeReach432
