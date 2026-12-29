import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Ring

/-! Absolute nonnegative ordered pair majorant with root-dependent
second factor. Only a uniform row bound enters, not cardinality. -/
noncomputable section
namespace XuGap.ActualStationaryCoverMajorant948
variable {I L:Type*}

set_option maxHeartbeats 600000 in
theorem pair_majorant (f:L→ℝ) (g:I→L→ℝ) (next:L→I) (C D:ℝ)
    (hf:∀r,0≤f r) (hg:∀x r,0≤g x r)
    (hfs:Summable f) (hgs:∀x,Summable (g x))
    (hF:∑'r,f r≤C) (hG:∀x,∑'r,g x r≤D) (hD:0≤D):
    Summable (fun p:L×L=>f p.1*g (next p.1) p.2) ∧
      (∑'p:L×L,f p.1*g (next p.1) p.2)≤C*D:=by
  let M(p:L×L):ℝ:=f p.1*g (next p.1) p.2
  have hMn:0≤M:=fun p=>mul_nonneg (hf p.1) (hg _ _)
  have hrow(r:L):Summable (fun s:L=>M (r,s)):=by
    change Summable (fun s:L=>f r*g (next r) s)
    exact (hgs (next r)).mul_left (f r)
  have hrowb(r:L):(∑'s:L,M (r,s))≤f r*D:=by
    change (∑' s:L,f r*g (next r) s)≤_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hG (next r)) (hf r)
  have hsum:Summable (fun r:L=>∑'s:L,M (r,s)):=by
    apply Summable.of_nonneg_of_le _ hrowb (hfs.mul_right D)
    intro r
    exact tsum_nonneg fun s=>hMn (r,s)
  have hM:Summable M:=(summable_prod_of_nonneg hMn).mpr ⟨hrow,hsum⟩
  refine ⟨hM,?_⟩
  change (∑'p:L×L,M p)≤C*D
  rw [hM.tsum_prod]
  calc
    _≤∑'r:L,f r*D:=hsum.tsum_le_tsum hrowb (hfs.mul_right D)
    _≤_:=by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right hF hD
end XuGap.ActualStationaryCoverMajorant948
end
#print axioms XuGap.ActualStationaryCoverMajorant948.pair_majorant
