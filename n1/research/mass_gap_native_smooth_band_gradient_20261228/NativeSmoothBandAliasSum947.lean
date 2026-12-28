import XuGap.NativeSmoothBandRealDenom947
namespace XuGap.NativeSmoothBandAliasSum947
noncomputable section
open scoped BigOperators
open Finset Real XuGap.NativeSmoothBandAlias947 XuGap.NativeSmoothBandRealDenom947
open XuGap.NativeOverlapGradientSymbol947

def axisWeight (r:ℤ) : ℝ := ((1+|(r:ℝ)|)^2)⁻¹
def aliasWeight (r:Alias) : ℝ := ∏ i:Fin 4,axisWeight (r i)
def axisSum : ℝ := ∑' r:ℤ,axisWeight r

theorem axisWeight_nonneg (r:ℤ) : 0≤axisWeight r:=by unfold axisWeight; positivity

theorem axisWeight_summable : Summable axisWeight := by
  have h : Summable (fun n:ℕ=>((n:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  have h' : Summable (fun n:ℕ=>(((n:ℝ)+1)^2)⁻¹) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  apply Summable.of_nat_of_neg
  · refine h'.congr fun n=>?_
    simp [axisWeight,abs_of_nonneg (by positivity :0≤(n:ℝ)),add_comm]
  · refine h'.congr fun n=>?_
    simp [axisWeight,abs_of_nonneg (by positivity :0≤(n:ℝ)),add_comm]

theorem axisSum_nonneg : 0≤axisSum := tsum_nonneg axisWeight_nonneg

/-- Original finite alias set may depend on M and p; one-dimensional
absolute p-series gives a uniform four-axis sum without any count of
aliases proportional to M⁴. -/
theorem aliasWeight_sum_bound (A:Finset Alias) :
    ∑ r∈A,aliasWeight r≤axisSum^4 := by
  classical
  let S := A.biUnion (fun r=>Finset.univ.image r)
  have hsub : A⊆Fintype.piFinset (fun _:Fin 4=>S) := by
    intro r hr
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  calc
    _≤∑ r∈Fintype.piFinset (fun _:Fin 4=>S),aliasWeight r:=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _=>Finset.prod_nonneg (fun i _=>axisWeight_nonneg (r i)))
    _=∏ i:Fin 4,∑ r∈S,axisWeight r:=by
      unfold aliasWeight
      exact Finset.sum_prod_piFinset S (fun (_:Fin 4) r=>axisWeight r)
    _≤∏ _:Fin 4,axisSum:=Finset.prod_le_prod (fun _ _=>Finset.sum_nonneg (fun _ _=>axisWeight_nonneg _))
      (fun _ _=>axisWeight_summable.sum_le_tsum S (fun r _=>axisWeight_nonneg r))
    _=_:=by simp

def boxProduct (M:ℕ) (q:Momentum) : ℝ := ∏ i:Fin 4,boxFactor M (q i)

theorem boxProduct_le_one (M:ℕ) (hM:0<M) (q:Momentum) (hq:∀ i,|q i|≤Real.pi) :
    |boxProduct M q|≤1 := by
  unfold boxProduct
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod (fun _ _=>abs_nonneg _) (fun i _=>boxFactor_le_one M hM (q i) (hq i))).trans_eq (by simp)

theorem boxProduct_alias_bound (M:ℕ) (hM:0<M) (p:Momentum) (hp:∀ i,|p i|≤Real.pi)
    (r:Alias) (hq:∀ i,|aliasArg M p r i|≤Real.pi) :
    (boxProduct M (aliasArg M p r))^8≤256*aliasWeight r := by
  have hh:=boxProduct_le_one M hM (aliasArg M p r) hq
  have hsq : (boxProduct M (aliasArg M p r))^2≤1 := by nlinarith [sq_nonneg (boxProduct M (aliasArg M p r)),abs_le.mp hh]
  have h8 : (boxProduct M (aliasArg M p r))^8≤(boxProduct M (aliasArg M p r))^2 := by
    rw [show (8:ℕ)=2*4 by norm_num,pow_mul]
    rw [pow_succ (n:=3)]
    exact ((mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg _) hsq : ((boxProduct M (aliasArg M p r))^2)^3≤1) (sq_nonneg _)).trans_eq (one_mul _))
  apply h8.trans
  unfold boxProduct aliasWeight
  rw [←Finset.prod_pow]
  have hpt (i:Fin 4) : (boxFactor M (aliasArg M p r i))^2≤4*axisWeight (r i) := by
    have h:=boxFactor_alias_bound M hM (p i) (hp i) (r i) (hq i)
    have hh:=pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,div_pow] at hh
    unfold axisWeight
    convert hh using 1
    ring
  calc
    _≤∏ i:Fin 4,4*axisWeight (r i):=Finset.prod_le_prod (fun _ _=>sq_nonneg _) (fun i _=>hpt i)
    _=_:=by rw [Finset.prod_mul_distrib]; norm_num

end
end XuGap.NativeSmoothBandAliasSum947
#print axioms XuGap.NativeSmoothBandAliasSum947.axisWeight_nonneg
#print axioms XuGap.NativeSmoothBandAliasSum947.axisWeight_summable
#print axioms XuGap.NativeSmoothBandAliasSum947.axisSum_nonneg
#print axioms XuGap.NativeSmoothBandAliasSum947.aliasWeight_sum_bound
#print axioms XuGap.NativeSmoothBandAliasSum947.boxProduct_le_one
#print axioms XuGap.NativeSmoothBandAliasSum947.boxProduct_alias_bound
