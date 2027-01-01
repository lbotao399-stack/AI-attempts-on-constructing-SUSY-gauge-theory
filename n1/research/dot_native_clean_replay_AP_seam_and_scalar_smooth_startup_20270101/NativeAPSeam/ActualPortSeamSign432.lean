import YM.CF.Lattice.Anti

/-! Exact AP seam change on the same finite torus. The target cut is
not silently identified with the original anticut=-1. A real diagonal
sign at every site gives the exact link phase, including the wrap. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 800000

def actualPortSeamSignOne432 {N:Side}(d x:ZMod N.val):ℂ :=
  if d.val < x.val then -1 else 1

theorem actualPortSeamSignOneSquare432 {N:Side}(d x:ZMod N.val):
    actualPortSeamSignOne432 d x * actualPortSeamSignOne432 d x=1 := by
  unfold actualPortSeamSignOne432
  split <;> norm_num

theorem actualPortSeamSignOneStep432 {N:Side}(d x:ZMod N.val):
    actualPortSeamSignOne432 d x * actualPortSeamSignOne432 d (x+1)=
      (if x=-1 then -1 else 1:ℂ)*(if x=d then -1 else 1:ℂ) := by
  have hN:N.val>0:=N.pos
  by_cases hn:N.val=1
  · have : Subsingleton (ZMod N.val):= by rw [hn]; infer_instance
    have hx:x=0:=Subsingleton.elim _ _
    have hd:d=0:=Subsingleton.elim _ _
    subst x;subst d
    simp [actualPortSeamSignOne432,show (-1:ZMod N.val)=0 from Subsingleton.elim _ _,
      show (1:ZMod N.val)=0 from Subsingleton.elim _ _]
  have hn':1<N.val:=by omega
  letI : Fact (1<N.val):=⟨hn'⟩
  have h1:(1:ZMod N.val).val=1:=ZMod.val_one N.val
  have hxv:=ZMod.val_lt x
  have hdv:=ZMod.val_lt d
  by_cases hx:x=-1
  · subst x
    have hlast:(-1:ZMod N.val).val=N.val-1:=by
      obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:N.val≠0)
      rw [hk,ZMod.val_neg_one];omega
    rw [neg_add_cancel]
    by_cases hd:d=-1
    · simp [actualPortSeamSignOne432,hd]
    · have hdlt:d.val<(-1:ZMod N.val).val:=by
        rw [hlast]
        have hne:d.val≠N.val-1:=fun e=>hd (ZMod.val_injective _ (e.trans hlast.symm))
        omega
      simp [actualPortSeamSignOne432,hd,Ne.symm hd,hdlt]
  · have hlast:(-1:ZMod N.val).val=N.val-1:=by
      obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:N.val≠0)
      rw [hk,ZMod.val_neg_one];omega
    have hxlt:x.val+1<N.val:=by
      have hne:x.val≠N.val-1:=fun e=>hx (ZMod.val_injective _ (e.trans hlast.symm))
      omega
    have hstep:(x+1).val=x.val+1:=by
      rw [ZMod.val_add_of_lt (by simpa [h1] using hxlt),h1]
    by_cases hxd:x=d
    · subst d
      simp [actualPortSeamSignOne432,hstep,hx]
    · have hne:x.val≠d.val:=fun h=>hxd (ZMod.val_injective _ h)
      have he:(d.val<x.val+1)↔d.val<x.val:=by omega
      simp only [actualPortSeamSignOne432,hstep,he,hx,hxd,if_false,one_mul]
      split <;> norm_num

def actualPortSeamSiteSign432 {N:Side}(d x:Site N):ℂ :=
  ∏ i:Axis,actualPortSeamSignOne432 (d i) (x i)

theorem actualPortSeamSiteSignSquare432 {N:Side}(d x:Site N):
    actualPortSeamSiteSign432 d x*actualPortSeamSiteSign432 d x=1 := by
  unfold actualPortSeamSiteSign432
  rw [←Finset.prod_mul_distrib]
  simp [actualPortSeamSignOneSquare432]

theorem actualPortSeamSiteStep432 {N:Side}(d x:Site N)(i:Axis):
    actualPortSeamSiteSign432 d x * actualPortSeamSiteSign432 d (advance i x)=
      seam (anticut N) x i*seam d x i := by
  unfold actualPortSeamSiteSign432
  rw [←Finset.prod_mul_distrib,Finset.prod_eq_single i]
  · change actualPortSeamSignOne432 (d i) (x i) *
      actualPortSeamSignOne432 (d i) ((x+YM.Lattice.step i:Site N) i)=_
    simp only [Pi.add_apply,Lattice.step,Pi.single_eq_same]
    exact actualPortSeamSignOneStep432 (d i) (x i)
  · intro a ha hne
    change actualPortSeamSignOne432 (d a) (x a) *
      actualPortSeamSignOne432 (d a) ((x+YM.Lattice.step i:Site N) a)=1
    simp [Lattice.step,Pi.single_apply,hne,Ne.symm hne,actualPortSeamSignOneSquare432]
  · simp
end
end Paper
#print axioms Paper.actualPortSeamSignOneStep432
#print axioms Paper.actualPortSeamSiteStep432
