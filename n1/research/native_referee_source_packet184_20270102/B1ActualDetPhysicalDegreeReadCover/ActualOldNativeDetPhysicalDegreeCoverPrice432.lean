import ActualOldNativeDetPhysicalReadCover432
/-! Original complete determinant degree physical parent-cover payment:
actual root belongs to one of the actual stored-read balls, each center
costs one cover unit, and the true inverse parent-ball cardinal pays
only one polynomial in b. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1DetCoverPriceN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1DetCoverPriceM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1DetCoverPriceMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)
variable {J:Type}[Fintype J]
theorem actualOldNativeDetDegreeSiteCoverPrice432(hL:0<L)(hNM:N.val=L*M.val)
    (label:J→Label)(f:J→ℝ)(hf:∀j,0≤f j)(α C:ℝ)(hα:0≤α)(hC:0≤C)
    (K b:ℕ)(hK:∀j,(actualOldNativeDetReadCenterSet432 N M L (label j)).card≤K)
    (hHit:∀p:Col,(∑j:J,if p∈actualFirstPhysicalDeterminantReads432 (label j) then f j else 0)≤C)
    (root:NativeSite M.val):
    (∑j:J,if root∈actualOldNativeDetReadSiteSupport432 N M L b (label j) then
      f j*Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L (label j)).card) else 0)≤
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*C*Real.exp (α*K):=by
  classical
  let P:Finset Col:=Finset.univ.filter (fun p=>root∈actualOldNativeRatioReadSiteBall432 N M L p b)
  let g:=fun j:J=>fun p:Col=>if p∈actualFirstPhysicalDeterminantReads432 (label j) then f j else 0
  have hg(j:J)(p:Col):0≤g j p:=by unfold g;split <;> simp [hf j]
  have hPoint(j:J):
    (if root∈actualOldNativeDetReadSiteSupport432 N M L b (label j) then
      f j*Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L (label j)).card) else 0)≤
      (∑p∈P,g j p)*Real.exp (α*K):=by
    by_cases hr:root∈actualOldNativeDetReadSiteSupport432 N M L b (label j)
    · rw [if_pos hr]
      obtain ⟨p,hp,hpr⟩:=(actualOldNativeDetReadSiteCover432 N M L b (label j) root).mp hr
      have hmem:p∈P:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpr⟩
      have h0:f j≤∑p∈P,g j p:=by
        have h:=Finset.single_le_sum (f:=g j) (fun q _=>hg j q) hmem
        simpa only [g,if_pos hp] using h
      have h1:Real.exp (α*(actualOldNativeDetReadCenterSet432 N M L (label j)).card)≤Real.exp (α*K):=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hK j) hα)
      exact mul_le_mul h0 h1 (Real.exp_nonneg _) ((hf j).trans h0)
    · rw [if_neg hr]
      exact mul_nonneg (Finset.sum_nonneg (fun p _=>hg j p)) (Real.exp_nonneg _)
  calc
    _≤∑j:J,(∑p∈P,g j p)*Real.exp (α*K):=Finset.sum_le_sum (fun j _=>hPoint j)
    _=(∑p∈P,∑j:J,g j p)*Real.exp (α*K):=by rw [←Finset.sum_mul,Finset.sum_comm]
    _≤(∑p∈P,C)*Real.exp (α*K):=mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun p _=>hHit p)) (Real.exp_nonneg _)
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldNativeRatioReadSiteRootCard432 N M L hL hNM b root) hC
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetDegreeSiteCoverPrice432
