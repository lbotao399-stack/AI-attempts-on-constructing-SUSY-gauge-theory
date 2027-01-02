import ActualOldNativeRatioPhysicalReadCover432
import ActualOldNativeRatioPhysicalVertexCoverBudget432
/-! Original actual physical site-hit price with the actual cover centers,
not exponential in number of sites of the balls. True native complete
ordered ratio read list, physical center map and same half chain caps. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualCenteredCellLabelCount851
  XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851 XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1ReadPriceN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1ReadPriceM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1ReadPriceMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local instance (priority := high) b1ReadPriceBEq:BEq (ActualOldOrdinaryNativeCol432 N):=instBEqOfDecidableEq
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {I:Type}[Fintype I][DecidableEq I][DecidableEq (RatioLabel (ActualOldOrdinaryNativeCol432 N) I)]
set_option maxHeartbeats 2000000
theorem actualOldNativeRatioPhysicalReadCoverPrice432(hL:0<L)(hNM:N.val=L*M.val)
    (A:Matrix Col Col ℝ)(O:NativeWindowRoster Col)(j:Col→ℝ)(β:ℂ)(y C:ℝ)(hy:0<y)(hC:0≤C)(hβ:‖β‖≤C*y)
    (loc:I↪Col)(η δ a α:ℝ)(hη:0≤η)(hδ:0≤δ)(ha:0≤a)(hα:0≤α)(hδsmall:δ*Real.exp α≤1/4)
    (hEr:rowCap (halfWeight d η (A*actualSymCovariance A O-1)) δ)
    (hEc:colCap (halfWeight d η (A*actualSymCovariance A O-1)) δ)
    (hAr:rowCap (halfWeight d η A) a)(hAc:colCap (halfWeight d η A) a)
    (F:Finset (RatioLabel Col I))(b:ℕ)(root:NativeSite M.val)
    (ℓ:ℝ)(hℓ:0≤ℓ)(hLin:∀i:I,ratioPrice A O j β (Real.sqrt y)⁻¹ loc (.linear i)≤ℓ):
    let π:=ratioPrice A O j β (Real.sqrt y)⁻¹ loc
    (∑l∈F.filter (fun l=>root∈actualOldNativeRatioReadSiteSupport432 N M L loc b l),
      π l*Real.exp (α*(actualOldNativeRatioReadCenterSet432 N M L loc l).card))≤
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*(ℓ*Real.exp α+6*δ*Real.sqrt (C/2)*a*Real.exp (3*α)):=by
  intro π
  let P:=fun p:Col=>actualOldNativeRatioReadSiteBall432 N M L p b
  let W:=fun l:RatioLabel Col I=>π l*Real.exp (α*(actualOldNativeRatioReadCenterSet432 N M L loc l).card)
  let T:=ℓ*Real.exp α+6*δ*Real.sqrt (C/2)*a*Real.exp (3*α)
  have hT:0≤T:=by unfold T;positivity
  have hπ(l:RatioLabel Col I):0≤π l:=Real.sqrt_nonneg _
  have hW(l:RatioLabel Col I):0≤W l:=mul_nonneg (hπ l) (Real.exp_nonneg _)
  have hroot:=actualOldNativeRatioSupportRootSum432 loc P F W (fun l _=>hW l) root
  change (∑l∈F.filter (fun l=>root∈actualOldNativeRatioSupportUnion432 loc P l),W l)≤_
  refine hroot.trans ?_
  calc
    _≤∑p∈Finset.univ.filter (fun p:Col=>root∈P p),T:=by
      apply Finset.sum_le_sum
      intro p hp
      have h:=actualOldNativeRatioPhysicalVertexCoverBudget432 A O j β y C hy hC hβ loc d η δ a hη hδ α 1 hα (by norm_num) (by simpa using hδsmall) ha (fun _ _=>dist_nonneg) hEr hEc hAr hAc F p ℓ hℓ hLin
      simp only [mul_one] at h
      refine (Finset.sum_le_sum (fun l hl=>?_)).trans h
      have hc:((actualOldNativeRatioReadCenterSet432 N M L loc l).card:ℝ)≤(ratioFullReads loc l).length:=by
        exact_mod_cast actualOldNativeRatioReadCenterCard432 N M L loc l
      unfold W
      calc
        _=π l*((ratioFullReads loc l).count p:ℝ)*Real.exp (α*(actualOldNativeRatioReadCenterSet432 N M L loc l).card):=mul_right_comm _ _ _
        _≤_:=by
          change _≤π l*((ratioFullReads loc l).count p:ℝ)*Real.exp (α*(ratioFullReads loc l).length)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc hα)) (mul_nonneg (hπ l) (Nat.cast_nonneg _))
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldNativeRatioReadSiteRootCard432 N M L hL hNM b root) hT
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalReadCoverPrice432
