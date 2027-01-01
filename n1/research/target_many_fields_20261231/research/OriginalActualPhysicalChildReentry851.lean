import OriginalActualColumnCountertermReentry851
import OriginalActualCenteredCellLabelCount851
import Mathlib.Tactic

/-! Exact original physical child fiber including periodic seam. No
abstract child count supplied: centered parent + literal residue is a
bijection of actual fine sites, hence each parent has exactly L^4
children. The original column reentry is on this literal fiber. -/
namespace XuGap.ActualColumnCountertermReentry851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualNativeFaceSelectorBall851 ActualCenteredCellLabelCount851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualChildFiber (L:ℕ)(p:NativeSite m):= {x:ActualFiniteSU2OverlapU01.Site n//nativeCenteredParent L x=p}
noncomputable instance (L:ℕ)(p:NativeSite m):Fintype (actualChildFiber (n:=n) L p):=by
  classical
  unfold actualChildFiber
  infer_instance

omit [NeZero n] in
theorem actualCenteredDigitBijective (L:ℕ)(hL:0<L)(hn:n=L*m):
    Function.Bijective (fun x:ActualFiniteSU2OverlapU01.Site n=>
      (nativeCenteredParent (m:=m) L x,nativeChildOffset L hL x)):=by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨nativeCenteredDigitInjective L hL hn,?_⟩
  simp [ActualFiniteSU2OverlapU01.Site,NativeSite,Fintype.card_pi,hn,mul_comm]
  ring

omit [NeZero n] in
theorem actualChildFiberOffsetBijective (L:ℕ)(hL:0<L)(hn:n=L*m)(p:NativeSite m):
    Function.Bijective (fun x:actualChildFiber (n:=n) L p=>nativeChildOffset L hL x.val):=by
  refine ⟨?_,?_⟩
  · intro x y he
    apply Subtype.ext
    apply nativeCenteredDigitInjective (m:=m) L hL hn
    exact Prod.ext (x.property.trans y.property.symm) he
  · intro u
    obtain ⟨x,hx⟩:=(actualCenteredDigitBijective L hL hn).surjective (p,u)
    exact ⟨⟨x,congrArg Prod.fst hx⟩,congrArg Prod.snd hx⟩

omit [NeZero n] in
theorem actualChildFiberCard (L:ℕ)(hL:0<L)(hn:n=L*m)(p:NativeSite m):
    Fintype.card (actualChildFiber (n:=n) L p)=L^4:=by
  have h:=Fintype.card_congr (Equiv.ofBijective _ (actualChildFiberOffsetBijective L hL hn p))
  simpa [Fintype.card_pi] using h

variable {V V' E E' : Type*}
 [AddCommGroup V][Module ℂ V] [AddCommGroup V'][Module ℂ V']
 [AddCommGroup E][Module ℂ E] [AddCommGroup E'][Module ℂ E']

omit [NeZero n] in
theorem actualPhysicalChildColumnReentry
    (L:ℕ)(hL:0<L)(hn:n=L*m)(p:NativeSite m)
    (M:V'≃ₗ[ℂ]V)(D:V→ₗ[ℂ]E)
    (Dchild:actualChildFiber (n:=n) L p→V'→ₗ[ℂ]E')
    (Tchild:actualChildFiber (n:=n) L p→E'→ₗ[ℂ]E)
    (hColumn:∀u w,Tchild u (Dchild u w)=D (M w))
    (Qchild:actualChildFiber (n:=n) L p→E')(N:E)(v z:V):
    let A:=(∑u,Tchild u (Qchild u))+N
    let Q:=A-D z
    Q+D v=(∑u,Tchild u (Qchild u+Dchild u (actualChildReading L M v z)))+N:=by
  have hs:(∑u,Tchild u (Dchild u (actualChildReading L M v z)))=D (v-z):=by
    simp_rw [hColumn,actualChildReading,map_smul,LinearEquiv.apply_symm_apply]
    rw [Finset.sum_const,Finset.card_univ,actualChildFiberCard L hL hn p,←Nat.cast_smul_eq_nsmul ℂ,
      smul_smul,mul_inv_cancel₀,one_smul]
    exact_mod_cast pow_ne_zero 4 (Nat.ne_of_gt hL)
  dsimp
  simp_rw [map_add]
  rw [Finset.sum_add_distrib,hs,map_sub]
  abel
end
end XuGap.ActualColumnCountertermReentry851
#print axioms XuGap.ActualColumnCountertermReentry851.actualCenteredDigitBijective
#print axioms XuGap.ActualColumnCountertermReentry851.actualChildFiberOffsetBijective
#print axioms XuGap.ActualColumnCountertermReentry851.actualChildFiberCard
#print axioms XuGap.ActualColumnCountertermReentry851.actualPhysicalChildColumnReentry
