import ActualOldRHSXiSignedTorusTransport432

/-! Literal physical affine transport of each displacement
cycle, retaining quotient coset and actual cyclic positions.
A physical signed affine map maps v to Av, hence no
orientation reversal within the directed v→Av cycle;
only a cyclic start shift from chosen quotient reps.
The same source also handles v and −v separately. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairColorWord851
noncomputable section
variable {n:ℕ}[NeZero n]
variable (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Site n)(v:Index)
local notation "v'" => signedAxis p e v
local notation "q" => cyclePeriod (n:=n) v'
local instance : NeZero q:=⟨(cyclePeriodPositive (n:=n) v').ne'⟩

def actualOldXiCycleOrigin432(c:DisplacementCycle (n:=n) v):
    DisplacementCycle (n:=n) v'×Fin q:=
  (cycleEquiv v').symm (actualOldXiAffineTorus432 p e t c.out)

def actualOldXiCyclePosition432(c:DisplacementCycle (n:=n) v)
    (k:Fin (cyclePeriod (n:=n) v)):Fin q:=
  (actualOldXiCycleOrigin432 p e t v c).2+
    Fin.cast (actualOldXiCyclePeriodEq432 (n:=n) p e v).symm k

theorem actualOldXiNsmulCycleMod432 (v:Index)(k:ℕ):
    (k%cyclePeriod (n:=n) v)•nativeDisplacement (n:=n) v=k•nativeDisplacement v:=by
  have hq:cyclePeriod (n:=n) v•nativeDisplacement (n:=n) v=0:=by
    unfold cyclePeriod
    rw [←addOrderOf_dvd_iff_nsmul_eq_zero]
  have he:=congrArg (fun a:ℕ=>a•nativeDisplacement (n:=n) v)
    (Nat.mod_add_div k (cyclePeriod (n:=n) v))
  simpa [add_nsmul,mul_nsmul,hq,add_zero] using he

theorem actualOldXiCycleTransport432(c:DisplacementCycle (n:=n) v)
    (k:Fin (cyclePeriod (n:=n) v)):
    actualOldXiAffineTorus432 p e t (cycleEquiv v (c,k))=
    cycleEquiv v' ((actualOldXiCycleOrigin432 p e t v c).1,actualOldXiCyclePosition432 p e t v c k):=by
  rw [actualCycleRead,actualOldXiAffineShift432,actualCycleRead]
  have ho:= (cycleEquiv v').apply_symm_apply (actualOldXiAffineTorus432 p e t c.out)
  change cycleEquiv v' (actualOldXiCycleOrigin432 p e t v c)=_ at ho
  rw [actualCycleRead] at ho
  rw [←ho]
  unfold actualOldXiCyclePosition432
  rw [Fin.val_add,actualOldXiNsmulCycleMod432,add_nsmul]
  simp [Fin.val_cast,add_assoc]

def actualOldXiCyclePositionEquiv432(c:DisplacementCycle (n:=n) v):
    Fin (cyclePeriod (n:=n) v)≃Fin q:=
  (Fin.castIso (actualOldXiCyclePeriodEq432 (n:=n) p e v).symm).trans
    (Equiv.addLeft (actualOldXiCycleOrigin432 p e t v c).2)

theorem actualOldXiCyclePositionEquiv_apply432(c:DisplacementCycle (n:=n) v)
    (k:Fin (cyclePeriod (n:=n) v)):
    actualOldXiCyclePositionEquiv432 p e t v c k=actualOldXiCyclePosition432 p e t v c k:=rfl

theorem actualOldXiCycleMapBijective432:
    Function.Bijective (fun c:DisplacementCycle (n:=n) v=>(actualOldXiCycleOrigin432 p e t v c).1):=by
  constructor
  · intro c d hcd
    let k:Fin (cyclePeriod (n:=n) v):=(actualOldXiCyclePositionEquiv432 p e t v d).symm
      (actualOldXiCyclePosition432 p e t v c ⟨0,cyclePeriodPositive v⟩)
    have hk:actualOldXiCyclePosition432 p e t v d k=
      actualOldXiCyclePosition432 p e t v c ⟨0,cyclePeriodPositive v⟩:=
      (actualOldXiCyclePositionEquiv432 p e t v d).apply_symm_apply _
    have he:actualOldXiAffineTorus432 p e t (cycleEquiv v (c,⟨0,cyclePeriodPositive v⟩))=
      actualOldXiAffineTorus432 p e t (cycleEquiv v (d,k)):=by
      rw [actualOldXiCycleTransport432,actualOldXiCycleTransport432,hcd,hk]
    exact congrArg Prod.fst ((cycleEquiv v).injective ((actualOldXiAffineTorus432 p e t).injective he))
  · intro c
    let x:Site n:=(actualOldXiAffineTorus432 p e t).symm (cycleEquiv v' (c,⟨0,cyclePeriodPositive v'⟩))
    let ck:=(cycleEquiv v).symm x
    refine ⟨ck.1,?_⟩
    have he:actualOldXiAffineTorus432 p e t (cycleEquiv v ck)=cycleEquiv v' (c,⟨0,cyclePeriodPositive v'⟩):=by
      simp [ck,x]
    rw [actualOldXiCycleTransport432] at he
    exact congrArg Prod.fst ((cycleEquiv v').injective he)

def actualOldXiCycleMap432 : DisplacementCycle (n:=n) v≃DisplacementCycle (n:=n) v':=
  Equiv.ofBijective _ (actualOldXiCycleMapBijective432 p e t v)

end
end XuGap.ActualRepairInstructionOrbit851
