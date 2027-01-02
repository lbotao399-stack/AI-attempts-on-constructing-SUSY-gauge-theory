import Step05ActualNativeDirectCoverPointLimit432
import Step05ActualNativeRectangularWeightedAdd432
import Mathlib.Analysis.Normed.Ring.InfiniteSum
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
local notation "MC" n=>n+1
local instance directCoverWeightN(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero _⟩
local instance directCoverWeightMetric(n:ℕ):PseudoMetricSpace (NativeSite (MC n)):=nativeCoarseMetric (MC n)
set_option maxHeartbeats 2000000
def rawTopNativeDirectCoverLength432(z:Fin 4→ℤ):ℕ:=∑j,(z j).natAbs

theorem rawTopNativeDirectCoverDist432(n:ℕ)(x:NativeSite (MC n))(z:Fin 4→ℤ):
    dist x (x+(fun j=>(z j:ZMod (MC n))))≤(rawTopNativeDirectCoverLength432 z:ℝ):=by
  classical
  change (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist x (x+(fun j=>(z j:ZMod (MC n)))):ℝ)≤_
  exact_mod_cast (show XuGap.ActualNativeFaceSelectorBall851.nativeSupDist x (x+(fun j=>(z j:ZMod (MC n))))≤
    rawTopNativeDirectCoverLength432 z from by
      apply Nat.find_min' (XuGap.ActualNativeFaceSelectorBall851.existsRadius x _)
      refine ⟨z,rfl,?_⟩
      intro j
      rw [←Int.natCast_natAbs]
      exact_mod_cast Finset.single_le_sum (f:=fun j:Fin 4=>(z j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ j))

variable {C D:Type}[Fintype C][Fintype D]
/-- True finite native cell transport of a fixed absolutely weighted
cover coefficient. Every displacement hits exactly one destination
and exactly one source even when several displacements alias.
No lattice cardinal factor. -/
theorem rawTopNativeDirectCoverCellWeighted432
    (K:C→D→(Fin 4→ℤ)→ℝ)(ρ:ℝ)(hρ:0≤ρ)
    (hK:∀c d,Summable (fun z=>Real.exp (ρ*(rawTopNativeDirectCoverLength432 z:ℝ))*|K c d z|))
    (n:ℕ):
    let A:=rawTopNativeDirectCoverCellEntry432 K n
    let B:=∑c:C,∑d:D,∑'z:Fin 4→ℤ,Real.exp (ρ*(rawTopNativeDirectCoverLength432 z:ℝ))*|K c d z|
    rawTopNativeRectCap432 Prod.fst Prod.fst ρ A B:=by
  classical
  intro A B
  let W:=fun (c:C)(d:D)(z:Fin 4→ℤ)=>Real.exp (ρ*(rawTopNativeDirectCoverLength432 z:ℝ))*|K c d z|
  let M:=fun (c:C)(d:D)=>∑'z,W c d z
  let S:=fun (x y:NativeSite (MC n))(c:C)(d:D)(z:Fin 4→ℤ)=>
    if x+(fun j=>(z j:ZMod (MC n)))=y then W c d z else 0
  have hW(c:C)(d:D)(z:Fin 4→ℤ):0≤W c d z:=by unfold W;positivity
  have hM(c:C)(d:D):0≤M c d:=tsum_nonneg (hW c d)
  have hS(x y:NativeSite (MC n))(c:C)(d:D):Summable (S x y c d):=
    Summable.of_nonneg_of_le (fun z=>by unfold S;split <;> positivity)
      (fun z=>by unfold S;split;exact le_rfl;exact hW c d z) (hK c d)
  have hPoint(x y:NativeSite (MC n))(c:C)(d:D):
      rawTopNativeRectWeight432 Prod.fst Prod.fst ρ A (x,c) (y,d)≤∑'z,S x y c d z:=by
    let f:=fun z:Fin 4→ℤ=>if x+(fun j=>(z j:ZMod (MC n)))=y then K c d z else 0
    have hAbs:Summable (fun z=>|f z|):=Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun z=>by
      unfold f
      split
      · exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
      · simp;positivity) (hK c d)
    have hDom(z:Fin 4→ℤ):Real.exp (ρ*dist x y)*|f z|≤S x y c d z:=by
      unfold f S W
      split <;> rename_i h
      · have hd:=rawTopNativeDirectCoverDist432 n x z
        rw [h] at hd
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hρ)) (abs_nonneg _)
      · simp
    change Real.exp (ρ*dist x y)*|∑'z,f z|≤_
    calc
      _≤Real.exp (ρ*dist x y)*(∑'z,|f z|):=
        mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=f) (by simpa only [Real.norm_eq_abs] using hAbs)) (Real.exp_nonneg _)
      _=∑'z,Real.exp (ρ*dist x y)*|f z|:=tsum_mul_left.symm
      _≤_:=Summable.tsum_le_tsum hDom (hAbs.mul_left _) (hS x y c d)
  have hRow(x:NativeSite (MC n))(c:C)(d:D):
      (∑y:NativeSite (MC n),∑'z,S x y c d z)=M c d:=by
    rw [←Summable.tsum_finsetSum (fun y _=>hS x y c d)]
    unfold M
    apply tsum_congr
    intro z
    unfold S
    simp
  have hCol(y:NativeSite (MC n))(c:C)(d:D):
      (∑x:NativeSite (MC n),∑'z,S x y c d z)=M c d:=by
    rw [←Summable.tsum_finsetSum (fun x _=>hS x y c d)]
    unfold M
    apply tsum_congr
    intro z
    unfold S
    have he(x:NativeSite (MC n)):x+(fun j=>(z j:ZMod (MC n)))=y↔x=y-(fun j=>(z j:ZMod (MC n))):=eq_sub_iff_add_eq.symm
    simp_rw [he]
    simp
  change 0≤∑c:C,∑d:D,M c d ∧ _ ∧ _
  refine ⟨Finset.sum_nonneg (fun c _=>Finset.sum_nonneg (fun d _=>hM c d)),?_,?_⟩
  · rintro ⟨x,c⟩
    calc
      _≤∑p:NativeSite (MC n)×D,∑'z,S x p.1 c p.2 z:=Finset.sum_le_sum (fun p _=>hPoint x p.1 c p.2)
      _=∑d:D,M c d:=by rw [Fintype.sum_prod_type,Finset.sum_comm];exact Finset.sum_congr rfl (fun d _=>hRow x c d)
      _≤_:=Finset.single_le_sum (fun c _=>Finset.sum_nonneg (fun d _=>hM c d)) (Finset.mem_univ c)
  · rintro ⟨y,d⟩
    calc
      _≤∑p:NativeSite (MC n)×C,∑'z,S p.1 y p.2 d z:=Finset.sum_le_sum (fun p _=>hPoint p.1 y p.2 d)
      _=∑c:C,M c d:=by rw [Fintype.sum_prod_type,Finset.sum_comm];exact Finset.sum_congr rfl (fun c _=>hCol y c d)
      _≤_:=Finset.sum_le_sum (fun c _=>Finset.single_le_sum (fun d _=>hM c d) (Finset.mem_univ d))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectCoverDist432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectCoverCellWeighted432
