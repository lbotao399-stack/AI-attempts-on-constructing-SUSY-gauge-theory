import ActualOldNativeBareCutBlockRange432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n:ℕ}[NeZero n]
open ActualOldNativeBareBlockRange432

theorem actualOldNativeBareAdvanceDist432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(μ:Fin 4):
    actualOldNativeBareBlockDist432 x (advance x μ)≤1:=by
  simpa [actualOldNativeBareBlockDist432,endSigned,stepEnd] using
    actualOldNativeWeakEndpointRadius432 x [Sum.inl μ]
theorem actualOldNativeBareRetreatDist432(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(μ:Fin 4):
    actualOldNativeBareBlockDist432 x (retreat x μ)≤1:=by
  simpa [actualOldNativeBareBlockDist432,endSigned,stepEnd] using
    actualOldNativeWeakEndpointRadius432 x [Sum.inr μ]

theorem actualOldNativeBareCutShiftRange432(cut:NativeSite n)(μ:Fin 4):
    ActualOldNativeBareBlockRange432 (fun U=>actualOldNativeBareCutShift432 cut U μ) 1 where
  localEq U V x y h:=by
    ext i j
    unfold actualOldNativeBareSiteBlock432 actualOldNativeBareCutShift432
    rw [h (x,μ) (by rw [selfDist];omega)]
  zero U x y h:=by
    have hy:y≠advance x μ:=fun e=>by subst y;have hh:=actualOldNativeBareAdvanceDist432 x μ;omega
    ext i j
    simp [actualOldNativeBareSiteBlock432,actualOldNativeBareCutShift432,hy]
theorem actualOldNativeBareCutShiftAdjRange432(cut:NativeSite n)(μ:Fin 4):
    ActualOldNativeBareBlockRange432 (fun U=>star (actualOldNativeBareCutShift432 cut U μ)) 1 where
  localEq U V x y h:=by
    ext i j
    change star (actualOldNativeBareCutShift432 cut U μ (y,j.1,j.2) (x,i.1,i.2))=
      star (actualOldNativeBareCutShift432 cut V μ (y,j.1,j.2) (x,i.1,i.2))
    by_cases hx:x=advance y μ
    · have hp:y=retreat x μ:=by rw [hx,retreat_advance]
      have hy:U (y,μ)=V (y,μ):=h _ (by rw [hp];exact actualOldNativeBareRetreatDist432 x μ)
      simp only [actualOldNativeBareCutShift432,hy]
    · simp [actualOldNativeBareCutShift432,hx]
  zero U x y h:=by
    have hx:x≠advance y μ:=by
      intro he
      have hp:y=retreat x μ:=by rw [he,retreat_advance]
      rw [hp] at h
      exact (not_lt_of_ge (actualOldNativeBareRetreatDist432 x μ)) h
    ext i j
    change star (actualOldNativeBareCutShift432 cut U μ (y,j.1,j.2) (x,i.1,i.2))=0
    simp [actualOldNativeBareCutShift432,hx]

theorem actualOldNativeBareCutHRange432(cut:NativeSite n):
    ActualOldNativeBareBlockRange432 (actualOldNativeBareCutH432 cut) 1:=by
  have hLap(μ:Fin 4):ActualOldNativeBareBlockRange432
      (fun U=>1-(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ+
        star (actualOldNativeBareCutShift432 cut U μ))) 1:=by
    simpa only [sub_eq_add_neg,←neg_smul] using add ((one (n:=n)).mono (by omega : 0≤1))
      ((add (actualOldNativeBareCutShiftRange432 cut μ) (actualOldNativeBareCutShiftAdjRange432 cut μ)).scale (-(1/2:ℂ)))
  have hDiff(μ:Fin 4):ActualOldNativeBareBlockRange432
      (fun U=>(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ-
        star (actualOldNativeBareCutShift432 cut U μ))) 1:=by
    simpa only [sub_eq_add_neg,neg_one_smul] using
      (add (actualOldNativeBareCutShiftRange432 cut μ) ((actualOldNativeBareCutShiftAdjRange432 cut μ).scale (-1))).scale (1/2)
  have h(μ:Fin 4):ActualOldNativeBareBlockRange432
      (fun U=>(1-(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ+
        star (actualOldNativeBareCutShift432 cut U μ)))+liftSpin (gammaSpin μ)*
        ((1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ-
        star (actualOldNativeBareCutShift432 cut U μ)))) 1:=
    add (hLap μ) (by simpa using mul (spin (n:=n) (gammaSpin μ)) (hDiff μ))
  have hX:=add (((one (n:=n)).scale (-1)).mono (by omega : 0≤1)) (sum Finset.univ _ 1 (fun i _=>h i))
  unfold actualOldNativeBareCutH432 chir
  simpa only [neg_one_smul,zero_add] using mul (spin (n:=n) gradingSpin) hX

theorem actualOldNativeBareCutSlackRange432(cut:NativeSite n):
    ActualOldNativeBareBlockRange432 (actualOldNativeBareCutSlack432 cut) 2:=by
  unfold actualOldNativeBareCutSlack432 slack
  simpa only [sub_eq_add_neg,←neg_smul] using
    add ((one (n:=n)).mono (by omega : 0≤2)) (((actualOldNativeBareCutHRange432 cut).pow 2).scale (-(1/256:ℂ)))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutHRange432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutSlackRange432
