import ActualOldRHSXiCycleRotationLaw432

/-! Exact actual directed cycle field transport by signed affine
physical site map. Pullback of word values through actual site
equivalence; each true coset and start rotation is paid once.
No arbitrary independent recoloring. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851 ActualRepairColorWord851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(t:Site n)(v:Index)
local notation "v'" => signedAxis p e v
local notation "q" => cyclePeriod (n:=n) v'
local instance : NeZero q:=⟨(cyclePeriodPositive (n:=n) v').ne'⟩

def actualOldXiCycleColorsPush432(a:CycleColors (n:=n) v):CycleColors (n:=n) v':=
  fun c k=>actualCycleColor v a
    ((actualOldXiAffineTorus432 p e t).symm (cycleEquiv v' (c,k)))

theorem actualOldXiCycleColorsPushRead432(a:CycleColors (n:=n) v)(x:Site n):
    actualCycleColor v' (actualOldXiCycleColorsPush432 p e t v a)
      (actualOldXiAffineTorus432 p e t x)=actualCycleColor v a x:=by
  unfold actualCycleColor actualOldXiCycleColorsPush432
  simp [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem actualOldXiCycleColorsPushWord432(a:CycleColors (n:=n) v)
    (c:DisplacementCycle (n:=n) v)(k:Fin (cyclePeriod (n:=n) v)):
    actualOldXiCycleColorsPush432 p e t v a (actualOldXiCycleMap432 p e t v c)
      (actualOldXiCyclePosition432 p e t v c k)=a c k:=by
  unfold actualOldXiCycleColorsPush432
  rw [←actualOldXiCycleTransport432,Equiv.symm_apply_apply,actualCycleColorRead]

theorem actualOldXiCycleColorsPushWordLaw432(a:CycleColors (n:=n) v)
    (c:DisplacementCycle (n:=n) v):
    cycLaw q (actualOldXiCycleColorsPush432 p e t v a (actualOldXiCycleMap432 p e t v c))=
      cycLaw (cyclePeriod (n:=n) v) (a c):=by
  let off:Fin q:=(actualOldXiCycleOrigin432 p e t v c).2
  let w:Words q:=actualOldXiCycleColorsPush432 p e t v a (actualOldXiCycleMap432 p e t v c)
  have hw:(fun k:Fin q=>w(k+off))=
      (fun k:Fin q=>a c (Fin.cast (actualOldXiCyclePeriodEq432 (n:=n) p e v) k)):=by
    funext k
    have hh:=actualOldXiCycleColorsPushWord432 p e t v a c
      (Fin.cast (actualOldXiCyclePeriodEq432 (n:=n) p e v) k)
    simpa [w,off,actualOldXiCyclePosition432,add_comm] using hh
  rw [←actualOldRHSXiCycleRotateLawFin432 q w off,hw]
  exact cycLawListInvariant _ _ (by simp [actualOldXiCyclePeriodEq432 (n:=n) p e v])
    (by congr 1;apply List.ext_get <;> simp [actualOldXiCyclePeriodEq432 (n:=n) p e v])

theorem actualOldXiCycleColorsPushLaw432(a:CycleColors (n:=n) v):
    cycleProductLaw v' (actualOldXiCycleColorsPush432 p e t v a)=cycleProductLaw v a:=by
  unfold cycleProductLaw
  rw [←(actualOldXiCycleMap432 p e t v).prod_comp]
  exact Finset.prod_congr rfl (fun c _=>actualOldXiCycleColorsPushWordLaw432 p e t v a c)

/-- Uniform scaled auxiliary group marks use actual scaled
lattice affine map and fixed group left multiplication. -/
def actualOldXiScaledMarksPush432 {G:Type}[Group G](g:G)(m:ScaledMarks n G):
    ScaledMarks n G:=
  fun x=>g*m ((actualOldXiAffineTorus432 (n:=384*n) p e
    (fun j=>384*(t j).val)).symm x)

theorem actualOldXiScaledMarksPushLaw432 {G:Type}[Group G][Fintype G](g:G)(m:ScaledMarks n G):
    scaledMarkLaw n (actualOldXiScaledMarksPush432 p e t g m)=scaledMarkLaw n m:=rfl

end
end XuGap.ActualRepairInstructionOrbit851
