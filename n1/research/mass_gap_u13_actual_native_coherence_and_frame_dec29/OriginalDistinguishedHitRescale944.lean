import Mathlib

/-! Original Fixed comparison item 4: scale positive envelope of
all actual difference occurrences to allowed small hit epsilon and
undo once on each nonempty ordered difference monomial. No inverse
of a rare original activity. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalDistinguishedMono944 {I:Type*} [DecidableEq I]
    (s:Finset I) (D:I→ℝ) (d:I→ℝ) (r:ℝ)
    (hr:0≤r) (hr1:r≤1) (hs:s.Nonempty)
    (hD:∀ i∈s,0≤D i) (hd:∀ i∈s,0≤d i) (hbound:∀ i∈s,d i≤r*D i):
    ∏ i∈s,d i ≤ r*(∏ i∈s,D i) := by
  calc
    _≤∏ i∈s,r*D i:=Finset.prod_le_prod hd hbound
    _=r^s.card*(∏ i∈s,D i):=by rw [Finset.prod_mul_distrib,Finset.prod_const]
    _≤_:=by
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg hD)
      have hcard:=Finset.card_pos.mpr hs
      obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hcard.ne'
      rw [hk,pow_succ]
      exact mul_le_of_le_one_left hr (pow_le_one₀ hr hr1)

theorem originalDistinguishedListHit944 {L I:Type*} [Fintype L] [DecidableEq I]
    (S:L→Finset I) (D d:L→I→ℝ) (a:L→ℝ) (r:ℝ)
    (hr:0≤r) (hr1:r≤1) (hs:∀ l,(S l).Nonempty)
    (ha:∀ l,0≤a l) (hD:∀ l,∀ i∈S l,0≤D l i)
    (hd:∀ l,∀ i∈S l,0≤d l i) (hbound:∀ l,∀ i∈S l,d l i≤r*D l i):
    (∑ l,a l*(∏ i∈S l,d l i)) ≤ r*(∑ l,a l*(∏ i∈S l,D l i)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have h:=mul_le_mul_of_nonneg_left
    (originalDistinguishedMono944 (S l) (D l) (d l) r hr hr1 (hs l) (hD l) (hd l) (hbound l))
    (ha l)
  convert h using 1;ring

theorem originalDistinguishedTsumHit944 {L I:Type*} [DecidableEq I]
    (S:L→Finset I) (D d:L→I→ℝ) (a:L→ℝ) (r:ℝ)
    (hr:0≤r) (hr1:r≤1) (hs:∀ l,(S l).Nonempty)
    (ha:∀ l,0≤a l) (hD:∀ l,∀ i∈S l,0≤D l i)
    (hd:∀ l,∀ i∈S l,0≤d l i) (hbound:∀ l,∀ i∈S l,d l i≤r*D l i)
    (hSum:Summable fun l=>a l*(∏ i∈S l,D l i)):
    (∑' l,a l*(∏ i∈S l,d l i)) ≤ r*(∑' l,a l*(∏ i∈S l,D l i)) := by
  let f:=fun l=>a l*(∏ i∈S l,d l i)
  let g:=fun l=>r*(a l*(∏ i∈S l,D l i))
  have hf0:∀ l,0≤f l:=fun l=>mul_nonneg (ha l) (Finset.prod_nonneg (hd l))
  have hfg:∀ l,f l≤g l:=by
    intro l
    have h:=mul_le_mul_of_nonneg_left
      (originalDistinguishedMono944 (S l) (D l) (d l) r hr hr1 (hs l) (hD l) (hd l) (hbound l))
      (ha l)
    convert h using 1; unfold g;ring
  have hg:Summable g:=hSum.mul_left _
  have hf:=Summable.of_nonneg_of_le hf0 hfg hg
  calc
    _≤∑' l,g l:=hf.tsum_le_tsum hfg hg
    _=_:=by unfold g;rw [tsum_mul_left]

#print axioms originalDistinguishedMono944
#print axioms originalDistinguishedListHit944
#print axioms originalDistinguishedTsumHit944
end
end XuGap
