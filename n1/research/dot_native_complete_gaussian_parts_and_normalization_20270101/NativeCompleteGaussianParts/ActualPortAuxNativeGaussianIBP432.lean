import ActualPortAuxNativeRightGaussianDerivative432
/-! Full native exact Gaussian-parts source. The original actual
right-derivative local contraction is fully supplied, not an input
assumption. The Gaussian kernel uses the actual doubled exterior
basis and signed charge-square. -/
namespace Paper
open YM YM.CF Matrix Module CliffordAlgebra Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
variable {C B:Matrix n n ℂ}(a:Cᵀ= -C)(s:C*C= -1)
include a in
lemma actualPortNativeBlockSlope432 (r : n) : actualPortAuxSlopeNative432 (fromBlocks (-C) 0 0 B) (Sum.inl r)=∑ q, C r q • (actualPortGrassGen432 (Sum.inl q) : actualPortGrass432 (n ⊕ n)) := by
  unfold actualPortAuxSlopeNative432
  simp only [Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,Matrix.zero_apply,sub_self,zero_smul,Finset.sum_const_zero,
    add_zero,Matrix.neg_apply,Finset.smul_sum,smul_smul]
  refine Finset.sum_congr rfl fun q _ => ?_
  have : C q r=-C r q := congrFun (congrFun a r) q
  rw [this]; congr 1; ring
include a s in
/-- Integration by parts in the Gaussian variable. -/
lemma actualPortNativeGaussianParts432 (Y : actualPortGrass432 (n ⊕ n)) (q : n) : actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-C) 0 0 B)*(Y*actualPortGrassGen432 (Sum.inl q)))=
    ∑ r, C q r*actualPortBerezinLight432 (actualPortGrassGaussian432 (fromBlocks (-C) 0 0 B)*actualPortAuxDeriv432 (Sum.inl r) Y) := by
  set M := fromBlocks (-C) 0 0 B
  have cen : ∀ y : actualPortGrass432 (n ⊕ n), actualPortGrassGaussian432 M*y=y*actualPortGrassGaussian432 M := fun y => (actualPortGrassGaussianCommute432 M y).eq
  have d : ∀ r, actualPortBerezinLight432 (actualPortGrassGaussian432 M*(Y*actualPortAuxSlopeNative432 M (Sum.inl r)))=-actualPortBerezinLight432 (actualPortGrassGaussian432 M*actualPortAuxDeriv432 (Sum.inl r) Y) := fun r => by
    have h := actualPortAuxBerezinDeriv432 (Sum.inl r) (Y*actualPortGrassGaussian432 M)
    rw [actualPortAuxPassesGaussian432,actualPortAuxDerivGaussian432,map_add,← cen (actualPortAuxDeriv432 _ _),← mul_assoc,← cen,mul_assoc] at h
    exact eq_neg_of_add_eq_zero_left h
  have g : (actualPortGrassGen432 (Sum.inl q) : actualPortGrass432 (n ⊕ n))=-∑ r, C q r • actualPortAuxSlopeNative432 M (Sum.inl r) := by
    simp only [M,actualPortNativeBlockSlope432 a,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul,← Matrix.mul_apply,s,Matrix.neg_apply,Matrix.one_apply,neg_smul,ite_smul,one_smul,zero_smul,Finset.sum_neg_distrib,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,neg_neg]
  rw [g,mul_neg,mul_neg,map_neg,Finset.mul_sum,Finset.mul_sum,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [mul_smul_comm,mul_smul_comm,map_smul,d,smul_eq_mul]; ring

include a s in
theorem actualPortAuxIBPCompleteNative432:actualPortAuxIBPNativeCore432 C B:=by
  intro Y q
  exact actualPortNativeGaussianParts432 a s Y q
end
end Paper
#print axioms Paper.actualPortNativeBlockSlope432
#print axioms Paper.actualPortNativeGaussianParts432
#print axioms Paper.actualPortAuxIBPCompleteNative432
