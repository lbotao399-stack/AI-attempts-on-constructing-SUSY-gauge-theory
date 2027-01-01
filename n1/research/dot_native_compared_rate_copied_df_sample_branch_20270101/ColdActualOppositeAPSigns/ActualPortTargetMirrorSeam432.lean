import ActualPortTargetMirrorGeometry432
import ActualPortSeamSign432
/-! Exact original anticut→target opposite cut seam signs for
a negative past matter site and its true reflected partner. The
opposite cut lies N/2; strict matter val>N/2 is sufficient, not an
assumed sign independent of x near the seam. -/
namespace Paper
open YM YM.CF YM.Lattice Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 450000

theorem actualPortTargetMirrorVal432(N:Side)(x:ZMod N.val):
    (-1-x:ZMod N.val).val=N.val-1-x.val:=by
  have hx:=ZMod.val_lt x
  have h:N.val-1-x.val+1+x.val=N.val:=by omega
  have he:=congrArg (fun n:ℕ=>(n:ZMod N.val)) h
  push_cast at he
  rw [ZMod.natCast_self,ZMod.natCast_zmod_val] at he
  have hc:((N.val-1-x.val:ℕ):ZMod N.val)=-1-x:=by
    calc
      _=((N.val-1-x.val:ℕ):ZMod N.val)+1+x-1-x:=by abel
      _=-1-x:=by rw [he]; simp
  rw [←hc,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

theorem actualPortTargetMirrorSeamOnePast432(N:Side)(x:ZMod N.val)
    (hx:N.val/2<x.val):
    actualPortSeamSignOne432 (N:=N) ((N.val/2:ℕ):ZMod N.val) x*
      actualPortSeamSignOne432 (N:=N) ((N.val/2:ℕ):ZMod N.val) (-1-x)=-1:=by
  have hN:0<N.val:=N.property
  have hv:=ZMod.val_lt x
  have hhalf:((N.val/2:ℕ):ZMod N.val).val=N.val/2:=by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  unfold actualPortSeamSignOne432
  rw [hhalf,actualPortTargetMirrorVal432]
  simp [hx,show ¬N.val/2<N.val-1-x.val by omega]

theorem actualPortTargetMirrorSeamPast432(N:Side)(x:Site N)
    (hx:N.val/2<(x 3).val):
    let d:Site N:=fun _=>((N.val/2:ℕ):ZMod N.val)
    actualPortSeamSiteSign432 d x *
      actualPortSeamSiteSign432 d (YM.CF.Fixed.partnerSite N 3 x)=-1:=by
  intro d
  unfold actualPortSeamSiteSign432
  rw [←Finset.prod_mul_distrib,Finset.prod_eq_single (3:Axis)]
  · rw [actualPortTargetMirrorMatter432]
    simp only [Function.update_self]
    exact actualPortTargetMirrorSeamOnePast432 N (x 3) hx
  · intro i hi hne
    rw [actualPortTargetMirrorMatter432,Function.update_of_ne hne]
    exact actualPortSeamSignOneSquare432 _ _
  · simp
end
end Paper
#print axioms Paper.actualPortTargetMirrorVal432
#print axioms Paper.actualPortTargetMirrorSeamOnePast432
#print axioms Paper.actualPortTargetMirrorSeamPast432
