import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Complex.Basic
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace XuGap.ActualU2LabeledMinorOrbit
noncomputable section
open scoped BigOperators
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev InjectiveLabels (I J:Type*) := {f:I→J//Function.Injective f}
abbrev SelectionFrames (I J:Type*) [DecidableEq J] := Σ S:Finset J,(I≃↥S)
def frameLabels (x:SelectionFrames I J):InjectiveLabels I J :=
  ⟨fun i=>(x.2 i).val,fun i j h=>x.2.injective (Subtype.ext h)⟩
theorem frameLabels_image (x:SelectionFrames I J):
    Finset.univ.image (frameLabels x).val=x.1 := by
  ext j
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact (x.2 i).property
  · intro h
    obtain ⟨i,hi⟩:=x.2.surjective ⟨j,h⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
theorem frameLabels_injective:Function.Injective (frameLabels (I:=I) (J:=J)) := by
  intro x y h
  have he:x.1=y.1:=by rw [←frameLabels_image x,h,frameLabels_image]
  rcases x with ⟨S,e⟩
  rcases y with ⟨T,f⟩
  change S=T at he
  subst T
  congr 1
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact congrArg (fun z:InjectiveLabels I J=>z.val i) h
theorem frameLabels_surjective:Function.Surjective (frameLabels (I:=I) (J:=J)) := by
  intro f
  let S:=Finset.univ.image f.val
  let e:I→↥S:=fun i=>⟨f.val i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have he:Function.Bijective e := by
    refine ⟨fun i j h=>f.property (congrArg Subtype.val h),?_⟩
    intro x
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩
  refine ⟨⟨S,Equiv.ofBijective e he⟩,?_⟩
  apply Subtype.ext
  rfl
def frameLabelsEquiv : SelectionFrames I J≃InjectiveLabels I J :=
  Equiv.ofBijective frameLabels ⟨frameLabels_injective,frameLabels_surjective⟩
def canonicalFrame (S:Finset J) (h:S.card=Fintype.card I):I≃↥S :=
  Fintype.equivOfCardEq (by simpa using h.symm)
theorem selectionFrame_card (S:Finset J) (h:S.card=Fintype.card I):
    Fintype.card (I≃↥S)=(Fintype.card I).factorial := by
  let e:=canonicalFrame (I:=I) S h
  let E:(I≃↥S)≃Equiv.Perm I :=
    {toFun:=fun f=>f.trans e.symm,invFun:=fun π=>π.trans e,
     left_inv:=fun f=>by ext i; simp,
     right_inv:=fun π=>by ext i; simp}
  rw [Fintype.card_congr E,Fintype.card_perm]
theorem wrong_size_no_frame (S:Finset J) (h:S.card≠Fintype.card I):
    IsEmpty (I≃↥S) := ⟨fun e=>h (by simpa using (Fintype.card_congr e).symm)⟩
theorem labeled_sum_by_image (g:(I→J)→ℂ) (P:Finset J→ℂ)
    (hn:∀ f,¬Function.Injective f→g f=0)
    (h:∀ f,Function.Injective f→g f=P (Finset.univ.image f)):
    ∑ f:I→J,g f=((Fintype.card I).factorial:ℂ)*∑ S:Finset J,if S.card=Fintype.card I then P S else 0 := by
  classical
  calc
    _ = ∑ f:InjectiveLabels I J,g f.val := by
      calc
        _ = ∑ f∈Finset.univ.filter (fun f:I→J=>Function.Injective f),g f := by
          apply (Finset.sum_subset (Finset.filter_subset _ _) _).symm
          intro f _ hf
          exact hn f (by simpa using hf)
        _ = _ := by
          rw [←Finset.sum_subtype_eq_sum_filter]
          simp
    _ = ∑ x:SelectionFrames I J,P x.1 := by
      apply Fintype.sum_equiv (frameLabelsEquiv.symm)
      intro f
      have he:frameLabels (frameLabelsEquiv.symm f)=f:=frameLabelsEquiv.apply_symm_apply f
      rw [h f.val f.property,←frameLabels_image (frameLabelsEquiv.symm f),he]
    _ = _ := by
      rw [Fintype.sum_sigma]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hs:S.card=Fintype.card I
      · rw [if_pos hs]
        change (∑ _ : I≃↥S,P S)=_
        rw [Finset.sum_const,Finset.card_univ,selectionFrame_card S hs,nsmul_eq_mul]
      · letI:=wrong_size_no_frame (I:=I) S hs
        simp [hs]
#print axioms frameLabels_image
#print axioms frameLabels_injective
#print axioms frameLabels_surjective
#print axioms selectionFrame_card
#print axioms wrong_size_no_frame
#print axioms labeled_sum_by_image
end
end XuGap.ActualU2LabeledMinorOrbit
