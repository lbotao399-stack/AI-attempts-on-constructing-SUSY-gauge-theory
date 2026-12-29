import XuGap.OriginalRNClosureReadOps851
namespace XuGap
noncomputable section
open Set Filter Topology Finset
variable {X Y:Type} [NormedRing X] [NormedAlgebra ℂ X] [NormedRing Y] [NormedAlgebra ℂ Y]
 (B:ℕ→X) (R:closure (range B)→Y)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
 (hD:∀ x y,dist (R x) (R y)≤dist x y)

include hAdd hA in
omit [NormedAlgebra ℂ X] [NormedAlgebra ℂ Y] in
theorem originalRNReadEq_add851 {a a':X} {b b':Y} (h:OriginalRNReadEq851 B R a b)
    (h':OriginalRNReadEq851 B R a' b'):
    OriginalRNReadEq851 B R (a+a') (b+b'):=by
  obtain ⟨ha,hb⟩:=h
  obtain ⟨ha',hb'⟩:=h'
  exact ⟨hAdd ⟨a,ha⟩ ⟨a',ha'⟩,(hA ⟨a,ha⟩ ⟨a',ha'⟩).trans (by rw [hb,hb'])⟩

include hSmul hS in
theorem originalRNReadEq_smul851 {a:X} {b:Y} (h:OriginalRNReadEq851 B R a b) (c:ℂ):
    OriginalRNReadEq851 B R (c•a) (c•b):=by
  obtain ⟨ha,hb⟩:=h
  exact ⟨hSmul c ⟨a,ha⟩,(hS c ⟨a,ha⟩).trans (by rw [hb])⟩

include hSmul hS in
theorem originalRNReadEq_zero851:OriginalRNReadEq851 B R 0 0:=⟨
   by simpa using hSmul 0 ⟨B 0,subset_closure (mem_range_self 0)⟩,
   by simpa using hS 0 ⟨B 0,subset_closure (mem_range_self 0)⟩⟩

include hAdd hSmul hA hS in
theorem originalRNReadEq_sub851 {a a':X} {b b':Y} (h:OriginalRNReadEq851 B R a b)
    (h':OriginalRNReadEq851 B R a' b'):
    OriginalRNReadEq851 B R (a-a') (b-b'):=by
  simpa only [neg_one_smul,sub_eq_add_neg] using
    originalRNReadEq_add851 B R hAdd hA h (originalRNReadEq_smul851 B R hSmul hS h' (-1))

include hAdd hSmul hA hS in
theorem originalRNReadEq_sum851 {I:Type} (s:Finset I) (a:I→X) (b:I→Y)
    (h:∀ i∈s,OriginalRNReadEq851 B R (a i) (b i)):
    OriginalRNReadEq851 B R (∑ i∈s,a i) (∑ i∈s,b i):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa only [Finset.sum_empty] using originalRNReadEq_zero851 B R hSmul hS
  | insert i s hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact originalRNReadEq_add851 B R hAdd hA (h i (mem_insert_self _ _))
      (ih fun j hj=>h j (mem_insert_of_mem hj))

include hSmul hS hD in
theorem originalRNReadEq_norm851 {a:X} {b:Y} (h:OriginalRNReadEq851 B R a b):
    ‖b‖≤‖a‖:=by
  obtain ⟨ha,hb⟩:=h
  obtain ⟨h0,hR0⟩:=originalRNReadEq_zero851 B R hSmul hS
  have hd:=hD ⟨a,ha⟩ ⟨0,h0⟩
  rw [hb,hR0,dist_zero_right] at hd
  simpa only [Subtype.dist_eq,dist_zero_right] using hd

include hSmul hS hD in
theorem originalRNReadEq_limitZero851 (a:ℕ→X) (b:ℕ→Y)
    (h:∀ n,OriginalRNReadEq851 B R (a n) (b n)) (ha:Tendsto a atTop (𝓝 0)):
    Tendsto b atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>originalRNReadEq_norm851 B R hSmul hS hD (h n)) ?_
  simpa only [norm_zero] using ha.norm

#print axioms originalRNReadEq_add851
#print axioms originalRNReadEq_smul851
#print axioms originalRNReadEq_sub851
#print axioms originalRNReadEq_sum851
#print axioms originalRNReadEq_norm851
#print axioms originalRNReadEq_limitZero851
end
end XuGap
