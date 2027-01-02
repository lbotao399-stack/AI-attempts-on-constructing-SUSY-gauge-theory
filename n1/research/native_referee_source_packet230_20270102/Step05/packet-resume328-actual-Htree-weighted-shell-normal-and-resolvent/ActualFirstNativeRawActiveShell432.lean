import ActualFirstNativeUncutLtreeWeighted432
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact before-period native raw active shell price with finite
axis/color multiplicity. Use actual periodic minimum lift radius and
actual physical raw path-ball image. No independent abstract shell. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (N:ℕ+)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite (N*2).val):=nativeCoarseMetric (N*2).val

def actualFirstNativeRawShellConstant432(a:ℝ):ℝ:=∑'k:ℕ,192*(1+(k:ℝ))^4*Real.exp (-a*k)

theorem actualFirstNativeRawShellSummable432(a:ℝ)(ha:0<a):
    Summable (fun k:ℕ=>192*(1+(k:ℝ))^4*Real.exp (-a*k)):=by
  let q:=Real.exp (-a)
  have hq:0<q:=Real.exp_pos _
  have hql:q<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have h:=summable_pow_mul_geometric_of_norm_lt_one 4 (show ‖q‖<1 by simpa [Real.norm_eq_abs,abs_of_pos hq] using hql)
  have hshift:Summable (fun k:ℕ=>((k+1:ℕ):ℝ)^4*q^(k+1)):=(summable_nat_add_iff 1).mpr h
  have hscale:=hshift.mul_left (192/q)
  have hfun:(fun k:ℕ=>192*(1+(k:ℝ))^4*Real.exp (-a*k))=
      (fun k:ℕ=>(192/q)*(((k+1:ℕ):ℝ)^4*q^(k+1))):=by
    funext k
    simp only [Nat.cast_add,Nat.cast_one,pow_succ,show Real.exp (-a*(k:ℝ))=q^k by
      dsimp [q]; rw [←Real.exp_nat_mul]; congr 1; ring]
    rw [add_comm 1 (k:ℝ)]
    field_simp [hq.ne']
  rw [hfun]
  exact hscale

theorem actualFirstNativeRawMetricBallRead432(x y:Site (N*2).val)(R:ℕ)
    (h:XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite y)≤R):
    y∈actualFirstNativePathBall432 x R:=by
  classical
  obtain ⟨d,hd,hdB⟩:=XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec (toNativeSite x) (toNativeSite y)
  have hb(j:Fin 4):|d j|≤(R:ℤ):=(hdB j).trans (by exact_mod_cast h)
  let q:Fin 4→Fin (2*R+1):=fun j=>⟨(d j+(R:ℤ)).toNat,by have hh:=abs_le.mp (hb j);omega⟩
  have hq:(fun j=>((q j).val:ℤ)-(R:ℤ))=d:=by
    funext j
    change ((d j+(R:ℤ)).toNat:ℤ)-(R:ℤ)=d j
    have hh:=abs_le.mp (hb j)
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  unfold actualFirstNativePathBall432
  refine Finset.mem_image.mpr ⟨q,Finset.mem_univ _,?_⟩
  rw [hq]
  apply (Function.LeftInverse.injective (f:=actualA0OriginalNativeSiteCoord432) actualA0OriginalNativeSiteCoordInv432)
  funext j
  rw [actualA0OriginalNativeSignedEndCoord432,canonicalRoute_net]
  have he(u:Site (N*2).val):toNativeSite u j=actualA0OriginalNativeSiteCoord432 u j:=by
    unfold toNativeSite actualA0OriginalNativeSiteCoord432
    exact (finEquiv_cast _).symm
  rw [←he,←he]
  exact congrFun hd j

theorem actualFirstNativeRawActiveShell432(F:ActualAuxiliaryForestPaths (N*2).val)(x:Site (N*2).val)(a:ℝ)(ha:0<a):
    ∑j:↥(actualFirstNativeTreeActive432 N F),Real.exp (-a*dist (toNativeSite x) (toNativeSite j.val.1.1))≤actualFirstNativeRawShellConstant432 a:=by
  classical
  let D:=fun j:↥(actualFirstNativeTreeActive432 N F)=>XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) (toNativeSite j.val.1.1)
  let S:=Finset.univ.image D
  let f:=fun k:ℕ=>192*(1+(k:ℝ))^4*Real.exp (-a*k)
  have hs:=actualFirstNativeRawShellSummable432 a ha
  have hmaps:∀j∈(Finset.univ:Finset ↥(actualFirstNativeTreeActive432 N F)),D j∈S:=by intro j _;exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have he:(∑ j:↥(actualFirstNativeTreeActive432 N F),Real.exp (-a*(D j:ℝ)))=
      ∑ k∈S,∑ j∈Finset.univ.filter (fun j=>D j=k),Real.exp (-a*(D j:ℝ)):=
    (Finset.sum_fiberwise_of_maps_to hmaps (fun j=>Real.exp (-a*(D j:ℝ)))).symm
  change (∑ j:↥(actualFirstNativeTreeActive432 N F),Real.exp (-a*(D j:ℝ)))≤_
  rw [he]
  calc
    _≤∑k∈S,f k:=by
      apply Finset.sum_le_sum
      intro k _
      let C:=Finset.univ.filter (fun j:↥(actualFirstNativeTreeActive432 N F)=>D j=k)
      have hsub:C⊆Finset.univ.filter (fun j:↥(actualFirstNativeTreeActive432 N F)=>j.val.1.1∈actualFirstNativePathBall432 x k):=by
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualFirstNativeRawMetricBallRead432 N x j.val.1.1 k (Finset.mem_filter.mp hj).2.le⟩
      have hc:C.card≤(2*k+1)^4*12:=(Finset.card_le_card hsub).trans (actualFirstNativeUncutLtreeColLocalCount432 N F x k)
      have hsum:∑j∈C,Real.exp (-a*(D j:ℝ))=(C.card:ℝ)*Real.exp (-a*k):=by
        calc
          _=∑j∈C,Real.exp (-a*k):=Finset.sum_congr rfl (fun j hj=>by rw [(Finset.mem_filter.mp hj).2])
          _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
      change ∑j∈C,Real.exp (-a*(D j:ℝ))≤f k
      rw [hsum]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      calc
        (C.card:ℝ)≤(2*(k:ℝ)+1)^4*12:=by exact_mod_cast hc
        _≤(2*(k:ℝ)+2)^4*12:=by gcongr <;> linarith [show (0:ℝ)≤(k:ℝ) by positivity]
        _=192*(1+(k:ℝ))^4:=by ring
    _≤_:=hs.sum_le_tsum S (fun k _=>by positivity)
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawActiveShell432
