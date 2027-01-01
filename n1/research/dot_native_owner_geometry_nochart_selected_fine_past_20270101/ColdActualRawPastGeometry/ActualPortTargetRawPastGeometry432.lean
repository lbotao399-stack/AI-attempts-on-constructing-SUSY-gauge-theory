import ActualPortMarkedWholeWord432
import Mathlib.Data.ZMod.ValMinAbs
/-! Exact literal target raw past-link half for one local field at a
strict negative matter site. The four true doubled plaquette reads
stay in the closed negative gauge half (including spatial links on
the origin plane). Repeated directions handled separately as the
plaquette identity. This does not establish support of a retained
RG field after blocked birth. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube
noncomputable section
set_option maxHeartbeats 500000

def actualPortTargetPastLink432 {N:Side}(e:Site (N*2)×Fin 4):Prop:=
  if e.2=3 then (e.1 3).valMinAbs<0∨e.1 3=(N.val:ZMod (N*2:Side).val)
  else (e.1 3).valMinAbs≤0∨e.1 3=(N.val:ZMod (N*2:Side).val)

def actualPortTargetNode432 {N:Side}(x:Site N):Site (N*2):=
  fun i=>((2*(x i).val+1:ℕ):ZMod (N*2:Side).val)

theorem actualPortTargetNodePast432 {N:Side}(x:Site N)(hx:(x 3).valMinAbs<0):
    ((actualPortTargetNode432 x) 3).valMinAbs<0:=by
  have hN: (N*2:Side).val=2*N.val:=by change N.val*2=2*N.val; omega
  have hv:N.val/2<(x 3).val:=by
    by_contra! h
    exact (not_lt_of_ge ((x 3).valMinAbs_nonneg_iff.mpr h)) hx
  have hxlt:=ZMod.val_lt (x 3)
  change ((2*(x 3).val+1:ℕ):ZMod (N*2:Side).val).valMinAbs<0
  rw [ZMod.valMinAbs_natCast_of_half_lt (by omega) (by omega)]
  omega

theorem actualPortTargetNodeNextPast432 {N:Side}(x:Site N)(hx:(x 3).valMinAbs<0):
    ((actualPortTargetNode432 x+step 3:Site (N*2)) 3).valMinAbs≤0:=by
  have hN:(N*2:Side).val=2*N.val:=by change N.val*2=2*N.val; omega
  have hv:N.val/2<(x 3).val:=by
    by_contra! h
    exact (not_lt_of_ge ((x 3).valMinAbs_nonneg_iff.mpr h)) hx
  have hxlt:=ZMod.val_lt (x 3)
  have he:((actualPortTargetNode432 x+step 3:Site (N*2)) 3)=((2*(x 3).val+2:ℕ):ZMod (N*2:Side).val):=by
    simp [actualPortTargetNode432,step]
    rw [show 2*(x 3).val+2=2*(x 3).val+1+1 by omega]
    exact (Nat.cast_succ (R:=ZMod (N*2:Side).val) (2*(x 3).val+1)).symm
  rw [he]
  by_cases h:2*(x 3).val+2=(N*2:Side).val
  · rw [h,ZMod.natCast_self,ZMod.valMinAbs_zero]
  · rw [ZMod.valMinAbs_natCast_of_half_lt (by omega) (by omega)]
    omega

theorem actualPortTargetPastSquareReads432 {N:Side}(x:Site N)(hx:(x 3).valMinAbs<0)
    (i j:Fin 4)(hij:i≠j):
    let y:=actualPortTargetNode432 x
    actualPortTargetPastLink432 (N:=N) (y,i) ∧
    actualPortTargetPastLink432 (N:=N) (y+step i,j) ∧
    actualPortTargetPastLink432 (N:=N) (y,j) ∧
    actualPortTargetPastLink432 (N:=N) (y+step j,i):=by
  intro y
  have h0:(y 3).valMinAbs<0:=actualPortTargetNodePast432 x hx
  have h1:((y+step 3:Site (N*2)) 3).valMinAbs≤0:=actualPortTargetNodeNextPast432 x hx
  have hs:∀a:Axis,actualPortTargetPastLink432 (N:=N) (y,a):=by
    intro a
    unfold actualPortTargetPastLink432
    split_ifs <;> exact Or.inl (by first | exact h0 | exact h0.le)
  have ht:∀a b:Axis,a≠b→actualPortTargetPastLink432 (N:=N) (y+step a,b):=by
    intro a b hab
    unfold actualPortTargetPastLink432
    by_cases ha:a=3
    · subst a
      rw [if_neg (Ne.symm hab)]
      exact Or.inl h1
    · have h:(y+step a:Site (N*2)) 3=y 3:=by simp [step,ha,Ne.symm ha]
      simp only [Prod.fst,Prod.snd]
      rw [h]
      split_ifs <;> exact Or.inl (by first | exact h0 | exact h0.le)
  exact ⟨hs i,ht i j hij,hs j,ht j i (Ne.symm hij)⟩

theorem actualPortTargetPastStrength432 {N:Side}(x:Site N)(hx:(x 3).valMinAbs<0)
    (U V:TargetNativeGaugeField (N*2))(h:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e)
    (i j:Fin 4)(a:Fin 3):
    actualPortTargetStrengthLight432 U x i j a=actualPortTargetStrengthLight432 V x i j a:=by
  unfold actualPortTargetStrengthLight432 actualPortTargetPlaquette432
  by_cases hij:i=j
  · subst j
    simp
  · obtain ⟨hi,hij',hj,hji⟩:=actualPortTargetPastSquareReads432 x hx i j hij
    unfold actualPortTargetNode432 at hi hij' hj hji
    unfold step at hij' hji
    unfold actualPortTargetUnitStep432
    rw [h _ hi,h _ hij',h _ hj,h _ hji]
end
end Paper
#print axioms Paper.actualPortTargetNodePast432
#print axioms Paper.actualPortTargetNodeNextPast432
#print axioms Paper.actualPortTargetPastSquareReads432
#print axioms Paper.actualPortTargetPastStrength432
