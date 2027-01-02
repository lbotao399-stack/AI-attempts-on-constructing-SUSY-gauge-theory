import ActualFirstRawMIDPhysicalCore432
import OriginalActualGeneratedSeedGeometry851
import OriginalActualReplicaParent851

/-! Reentry of the exact original source-only ActualFirstHardCompoundCrossing432
through current strict actual first-mid coordinate reindex. Only missing
upstream definitions hardMidParent/FineLink/compoundNativeParent restored
verbatim from root independently strict first-card-anchor source. Never
coimport that isolated duplicate Paper/siteEquiv ecology.
Literal first hard-two→centered MID parent positive advance.
Hard crossing flag uses odd-root parity (including wrap), then the
already compiled original centered parentAdvance. Both flags are
formed from actual coordinates before reduction; do not infer a
crossing from modular endpoint inequality at a degenerate period. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaParent851
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Literal same actual hard parent as independently checked first-card-anchor.
No duplicated siteEquiv or Paper declaration from that isolated packet. -/
def hardMidParent (x : Paper.Lattice (N*2)) : Paper.Lattice N :=
  fun μ => (((x μ).val + 2*N.val-1)/2 : ℕ)

abbrev FineLink (N:ℕ+) := Paper.Lattice (N*2) × Fin 4

def compoundNativeParent (cutN : Paper.Lattice N) (x : Paper.Lattice (N*2)) :
    NativeSite M.val :=
  nativeCenteredParent (m:=M.val) L ((siteEquiv N cutN).symm (hardMidParent N x))


/-- Exact positive hard parity crossing, derived from the odd
root parent floor((x+2N−1)/2), not floor(x/2). -/
def actualFirstHardCrosses432 (x:Paper.Lattice (N*2))(j:Fin 4):Prop:=
  2∣(x j).val+(2*N.val-1)+1

instance (x:Paper.Lattice (N*2))(j:Fin 4):Decidable (actualFirstHardCrosses432 N x j):=by
  unfold actualFirstHardCrosses432
  infer_instance

theorem actualFirstHardMidParentAdvance432 (x:Paper.Lattice (N*2))(j i:Fin 4):
    hardMidParent N (x+Paper.unitStep j) i=
      hardMidParent N x i+(if j=i ∧ actualFirstHardCrosses432 N x j then 1 else 0):=by
  classical
  by_cases he:j=i
  · subst i
    unfold hardMidParent actualFirstHardCrosses432
    have hA(a:ℕ):a+2*N.val-1=a+(2*N.val-1):=by have hp:=N.pos;omega
    simp_rw [hA]
    simp only [Pi.add_apply,Paper.unitStep,Pi.single_eq_same,true_and]
    let a:ℕ:=(x j).val
    let c:ℕ:=2*N.val-1
    have hn:(N*2).val=2*N.val:=by change N.val*2=2*N.val;omega
    have h1:1<(N*2).val:=by rw [hn];have hp:=N.pos;omega
    have hv:(x j+1).val=(a+1)%(2*N.val):=by
      rw [ZMod.val_add,show (1:ZMod (N*2).val).val=1 from by simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt h1]
      simp only [a,hn]
    have hseam:(((a+1)%(2*N.val)+c)/2)%N.val=((a+c+1)/2)%N.val:=by
      rw [quotientSeam]
      congr 2
      omega
    rw [hv]
    change ((((a+1)%(2*N.val)+c)/2:ℕ):ZMod N.val)=
      (((a+c)/2:ℕ):ZMod N.val)+(if 2∣a+c+1 then 1 else 0)
    rw [←ZMod.natCast_mod _ N.val,hseam,ZMod.natCast_mod,Nat.succ_div]
    by_cases h:2∣a+c+1 <;> simp [h]
  · have hx:(x+Paper.unitStep (N:=N*2) j : Paper.Lattice (N*2)) i=x i:=by
      change x i+(Pi.single j (1:ZMod (N*2).val) : Fin 4→ZMod (N*2).val) i=x i
      rw [Pi.single_eq_of_ne (Ne.symm he)]
      exact add_zero _
    unfold hardMidParent
    rw [hx]
    simp [he]

/-- The actual hard parent advances precisely by the hard parity
flag, with its exact physical axis, before the soft stage. -/
theorem actualFirstHardMidParentStep432 (x:Paper.Lattice (N*2))(j:Fin 4):
    hardMidParent N (x+Paper.unitStep j)=
      if actualFirstHardCrosses432 N x j then hardMidParent N x+Paper.unitStep j else hardMidParent N x:=by
  by_cases h:actualFirstHardCrosses432 N x j
  · rw [if_pos h]
    funext i
    rw [actualFirstHardMidParentAdvance432]
    by_cases he:j=i
    · subst i; simp [h,Paper.unitStep]
    · simp [h,he,Paper.unitStep,Pi.single_apply,Ne.symm he]
  · rw [if_neg h]
    funext i
    rw [actualFirstHardMidParentAdvance432]
    simp [h]

/-- Actual compound crossing is the genuine hard crossing AND the
original native centered MID crossing. The hard parent in the
second factor is the real same physical parent, not a rotated or
uncentered predecessor. -/
def actualFirstCompoundCrosses432 (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2))(j:Fin 4):Prop:=
  actualFirstHardCrosses432 N x j ∧
    crosses L ((siteEquiv N cutN).symm (hardMidParent N x)) j

noncomputable instance (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2))(j:Fin 4):
    Decidable (actualFirstCompoundCrosses432 N L cutN x j):=Classical.dec _

/-- Actual centered final parent is the original physical
compoundNativeParent (no additional author cut translation in
the stationary B chart). -/
def actualFirstCenteredCompoundParent432 (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2)):Paper.Lattice M:=
  compoundNativeParent N M L cutN x

/-- Positive raw hard fine edge has same true final parent or the
true positive coarse neighbor according to BOTH actual flags. -/
theorem actualFirstCompoundParentStep432 (cutN:Paper.Lattice N)(hNM:N.val=L*M.val)
    (x:Paper.Lattice (N*2))(j:Fin 4):
    actualFirstCenteredCompoundParent432 N M L cutN (x+Paper.unitStep j)=
      if actualFirstCompoundCrosses432 N L cutN x j then
        actualFirstCenteredCompoundParent432 N M L cutN x+Paper.unitStep j
      else actualFirstCenteredCompoundParent432 N M L cutN x:=by
  classical
  have he:=actualFirstHardMidParentStep432 N x j
  by_cases hh:actualFirstHardCrosses432 N x j
  · rw [if_pos hh] at he
    let v:Site N.val:=(siteEquiv N cutN).symm (hardMidParent N x)
    have hmid:(siteEquiv N cutN).symm (hardMidParent N x+Paper.unitStep j)=advance v j:=by
      apply (siteEquiv N cutN).injective
      rw [Equiv.apply_symm_apply,advance_equal]
      simp [v]
    unfold actualFirstCenteredCompoundParent432 compoundNativeParent actualFirstCompoundCrosses432
    rw [he,hmid]
    by_cases hs:crosses L v j
    · rw [if_pos ⟨hh,hs⟩]
      funext i
      rw [parentAdvance L hNM v j i]
      by_cases hj:j=i
      · subst i; simp [hs,Paper.unitStep]; rfl
      · simp [hj,hs,Paper.unitStep,Pi.single_apply,Ne.symm hj]; rfl
    · rw [if_neg (fun h=>hs h.2)]
      funext i
      rw [parentAdvance L hNM v j i]
      simp [hs]; rfl
  · rw [if_neg hh] at he
    unfold actualFirstCenteredCompoundParent432 compoundNativeParent actualFirstCompoundCrosses432
    rw [he]
    simp [hh]

/-- Actual lifted crossing classification: first take the genuine
coordinate flag, then name the physical centered output bond.
This remains meaningful if a short modular period aliases endpoints. -/
def actualFirstCrossingBond432 (cutN:Paper.Lattice N)(e:FineLink N):Option (Paper.Lattice M×Fin 4):=
  if actualFirstCompoundCrosses432 N L cutN e.1 e.2 then
    some (actualFirstCenteredCompoundParent432 N M L cutN e.1,e.2) else none

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardMidParentAdvance432
#print axioms Step17Source.Occupied.HardTwo.actualFirstCompoundParentStep432
