import Mathlib.Tactic
import Mathlib.Data.Fintype.BigOperators
noncomputable section
open scoped Classical BigOperators
namespace ActualOldRootedPacketProducts
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
variable (R:ι→Type*) [∀i,Fintype (R i)] [∀i,Nonempty (R i)]
/-- Root choices for a fixed exact component roster, preserving dependent
physical support index. The underlying finite set contains each component
once via an injective actual label embedding. -/
def labels (lift:Sigma R→A)(f:∀i,R i):Finset A:=Finset.univ.image fun i=>lift ⟨i,f i⟩
theorem labels_inj(lift:Sigma R→A)(h:Function.Injective lift):Function.Injective (labels R lift):=by
  intro f g he
  funext i
  have hm:lift ⟨i,f i⟩∈labels R lift f:=Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [he] at hm
  obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hm
  have hσ:=h hj
  have hij:j=i:=congrArg Sigma.fst hσ
  subst j
  simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and] at hσ
  exact hσ.symm
/-- Every root assignment contributes the product of its exact local
weights; summing over all different sets gives the product of local sums.
No assumption on signs, positivity, or nonzero factors. -/
theorem root_product(lift:Sigma R→A)(h:Function.Injective lift)(w:A→ℝ):
    (∑ S:Finset A,if S∈Finset.univ.image (labels R lift) then ∏a∈S,w a else 0)=
      ∏i:ι,∑r:R i,w (lift ⟨i,r⟩):=by
  rw [←Finset.sum_filter]
  have he:Finset.univ.filter (fun S:Finset A=>S∈Finset.univ.image (labels R lift))=Finset.univ.image (labels R lift):=by ext S;simp
  rw [he,Finset.sum_image (fun _ _ _ _ hh=>labels_inj R lift h hh)]
  unfold labels
  calc
    _=∑f:(∀i,R i),∏i:ι,w (lift ⟨i,f i⟩):=by
      apply Finset.sum_congr rfl;intro f _
      apply Finset.prod_image
      intro i _ j _ hh
      have he: (⟨i,f i⟩:Sigma R)=⟨j,f j⟩:=h hh
      exact congrArg Sigma.fst he
    _=_:=(Fintype.prod_sum (fun i r=>w (lift ⟨i,r⟩))).symm
/-- Uniform split over original physical support roots has total one per
component. This is the exact multiplicity cancellation for `fueled`. -/
theorem uniform_root_product(lift:Sigma R→A)(h:Function.Injective lift)(w:A→ℝ)(K:ι→ℝ)
    (hw:∀i r,w (lift ⟨i,r⟩)=K i/Fintype.card (R i)):
    (∑ S:Finset A,if S∈Finset.univ.image (labels R lift) then ∏a∈S,w a else 0)=∏i:ι,K i:=by
  rw [root_product R lift h w]
  apply Finset.prod_congr rfl;intro i _
  simp only [hw,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hn:((Fintype.card (R i):ℕ):ℝ)≠0:=by exact_mod_cast (Fintype.card_pos (α:=R i)).ne'
  field_simp
end ActualOldRootedPacketProducts
#print axioms ActualOldRootedPacketProducts.labels_inj
#print axioms ActualOldRootedPacketProducts.root_product
#print axioms ActualOldRootedPacketProducts.uniform_root_product
