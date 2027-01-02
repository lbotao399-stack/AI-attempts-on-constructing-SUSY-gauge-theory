import ActualSameTagSir
/-! Exact finite full owner sum, retaining both equal-tag physical wings.
Neither the old mixed pulled nor NullW is invoked. Candidate source. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Matrix Finset Fock Scree Prism Haro Pastry Skye
open scoped Matrix BigOperators Classical
variable {N P B:Side}{S:StepData (Domain N B) (Domain P B)}
variable {G:Ratio (mid N B) (mid P B)}{t:ℝ}
variable (T:Rill.Arch G t)(W:Meter TailB G t)(p:0<t)
variable (tag:Bool)(F:RegBudget (mid P B))(D:Finset (Scree.Hub (mid P B)))
variable (J:Finset (Support (Domain P B)))
def sameInput (A:Cipher (mid P B)):Op (Single (mid P B)):=
  Matrix.of fun i j=>portB A.val (tag,i) (tag,j)
def sameStack :Op (Single (mid P B)):=
  ∑ i∈D,sameInput tag (F i 1)
def pulledSame (K:Op (Single (mid P B))):Op (Single (mid N B)):=
  ∑ X∈J,∑ Y∈J,
    if tag then (openQ G (bring p T) W X true)ᴴ*K*
      ((openQ G (bring p T) W Y true).map star)
    else (openQ G (bring p T) W X false)ᵀ*K*
      (openQ G (bring p T) W Y false)
def directSame :Op (Single (mid N B)):=
  pulledSame T W p tag J (sameStack tag F D)
lemma directSame_linear_split:
    directSame T W p tag F D J=
      ∑ i∈D,pulledSame T W p tag J (sameInput tag (F i 1)):=by
  unfold directSame sameStack pulledSame
  cases tag <;> simp only [if_true,if_false,Matrix.mul_sum,Matrix.sum_mul] <;>
    simp_rw [sum_comm (s:=D) (t:=J)]
lemma sameInput_outside (i:Scree.Hub (mid P B))(u v:Single (mid P B))
    (hf:Flour (camp i.val.2) (F i 1).val)
    (h:¬(u.1∈hue_I i.val.2 ∧ v.1∈hue_I i.val.2)):
    sameInput tag (F i 1) u v=0:=by
  unfold sameInput
  rw [Matrix.of_apply,port_eq]
  split_ifs
  · rfl
  have ht:({(tag,u),(tag,v)}:Finset (Dwell (mid P B))) ∉ Wheat (camp i.val.2):=by
    intro hh
    have hh:=mem_powerset.mp (mem_filter.mp hh).1
    apply h
    exact ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hh (by simp))).2⟩,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hh (by simp))).2⟩⟩
  rw [hf.door ht,mul_zero]

lemma directSame_blocks (hf:∀ i∈D,Flour (camp i.val.2) (F i 1).val)
    (q₁ q₂:Rock (mid N B)):
    frame_w (directSame T W p tag F D J) q₁ q₂=
      ∑ i∈D,∑ X∈J,∑ Y∈J,∑ r∈hue_I i.val.2,∑ s∈hue_I i.val.2,
        lyricSameMat T W p tag r s (F i) 1 X Y q₁ q₂:=by
  rw [directSame_linear_split]
  ext a b
  simp only [frame_w,Matrix.of_apply,Matrix.sum_apply,pulledSame]
  refine sum_congr rfl fun i hi=>sum_congr rfl fun X hx=>sum_congr rfl fun Y hy=>?_
  let K:=sameInput tag (F i 1)
  let Q(u v:Single (mid P B)):ℂ:=
    (if tag then star (openQ G (bring p T) W X tag u (q₁,a))
      else openQ G (bring p T) W X tag u (q₁,a))*K u v*
    (if tag then star (openQ G (bring p T) W Y tag v (q₂,b))
      else openQ G (bring p T) W Y tag v (q₂,b))
  have hm:
    (if tag then (openQ G (bring p T) W X true)ᴴ*K*
      ((openQ G (bring p T) W Y true).map star)
      else (openQ G (bring p T) W X false)ᵀ*K*
      (openQ G (bring p T) W Y false)) (q₁,a) (q₂,b)=
    ∑ u,∑ v,Q u v:=by
    cases tag <;> simp only [if_true,if_false,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.conjTranspose_apply,Matrix.map_apply,Q]
      <;> simp_rw [sum_mul] <;> rw [sum_comm]
  have ht(u v:Single (mid P B))(h:¬(u.1∈hue_I i.val.2 ∧ v.1∈hue_I i.val.2)):
      Q u v=0:=by unfold Q K; rw [sameInput_outside tag F i u v (hf i hi) h,mul_zero,zero_mul]
  rw [hm,Fintype.sum_prod_type]
  simp only [Matrix.sum_apply]
  rw [←sum_subset (subset_univ (hue_I i.val.2))]
  swap
  · intro r _ hr;exact sum_eq_zero fun a _=>sum_eq_zero fun v _=>ht _ _ (fun h=>hr h.1)
  apply sum_congr rfl
  intro r hr
  simp_rw [show ∀ d:SU.Slot,∑ v:Single (mid P B),Q (r,d) v=
      ∑ s:Rock (mid P B),∑ c:SU.Slot,Q (r,d) (s,c) from fun _=>Fintype.sum_prod_type ..]
  rw [sum_comm]
  rw [←sum_subset (subset_univ (hue_I i.val.2))]
  · apply sum_congr rfl
    intro s hs
    cases tag <;> simp only [lyricSameMat_true,lyricSameMat_false,Matrix.mul_apply,
      Matrix.star_apply,Matrix.transpose_apply,cc,Prism.mileT,Matrix.of_apply,Q,K,
      sameInput,openQ,Haro.fyL] <;> simp_rw [sum_mul] <;> rw [sum_comm] <;> rfl
  · intro s _ hs;exact sum_eq_zero fun a _=>sum_eq_zero fun d _=>ht _ _ (fun h=>hs h.2)
end YM.CF.Oath.SameTag
namespace YM.CF.Oath.SameTag
open Finset Fock Scree Prism Haro Pastry Skye
open scoped BigOperators Matrix Classical
variable {N P B:Side}{S:StepData (Domain N B) (Domain P B)}
variable {G:Ratio (mid N B) (mid P B)}{t:ℝ}
variable (T:Rill.Arch G t)(W:Meter TailB G t)(p:0<t)(ky:ℕ)
variable (F:InkD (mid P B))(X:Support (Domain P B))(O:Ride S)(tag:Bool)
variable (J:Finset (Support (Domain P B)×Support (Domain P B)))
lemma ownerCollapseSame (q₁ q₂:Rock (mid N B)):
    (∑ A:Ride S,wavySame (S:=S) T W p ky F X O A tag J q₁ q₂)=
      ∑ r∈hue_I X,∑ s∈hue_I X,∑ a∈J,
        lyricSameMat T W p tag r s F 1 a.1 a.2 q₁ q₂:=by
  unfold wavySame turnSame
  simp_rw [sum_comm (s:=(univ:Finset (Ride S))) (t:=hue_I X),
    sum_comm (s:=(univ:Finset (Ride S))) (t:=J)]
  refine sum_congr rfl fun r _=>sum_congr rfl fun s _=>sum_congr rfl fun a _=>?_
  unfold heatSame
  rw [sum_eq_single (O⊔mark_l S ky a.1⊔mark_l S ky a.2)]
  · simp
  · intro v _ hv; exact if_neg (Ne.symm hv)
  · simp
end YM.CF.Oath.SameTag
