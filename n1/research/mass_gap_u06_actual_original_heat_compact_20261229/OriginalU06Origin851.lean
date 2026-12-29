import XuGap.OriginalU06HeatTerm851
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
def originalU06Decay851 (n:ℕ):ℝ:=1/(1+(n:ℝ))^2
set_option maxHeartbeats 1000000 in
theorem originalU06Decay851_summable:Summable originalU06Decay851:=by
  unfold originalU06Decay851
  have h:Summable (fun k:ℕ=>1/((k:ℝ)+1)^2):=by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
  exact h.congr (fun k=>by rw [add_comm (k:ℝ)])
theorem originalU06Decay851_nonneg (n:ℕ):0≤originalU06Decay851 n:=by unfold originalU06Decay851;positivity
theorem originalU06Decay851_sum_le:(∑' n,originalU06Decay851 n)≤2:=by
  apply Real.tsum_le_of_sum_range_le originalU06Decay851_nonneg
  intro n
  simpa [originalU06Decay851] using (band_series (C:=1) (by norm_num) n)
theorem originalU06Decay851_pair_summable (c:ℝ) (hc:0≤c):
    Summable (fun u:ℕ×ℕ=>c*originalU06Decay851 u.1*originalU06Decay851 u.2):=by
  exact (originalU06Decay851_summable.mul_left c).mul_of_nonneg originalU06Decay851_summable
    (fun n=>mul_nonneg hc (originalU06Decay851_nonneg n)) originalU06Decay851_nonneg
set_option maxHeartbeats 1000000 in
theorem originalU06Decay851_pair_sum_le (c:ℝ) (hc:0≤c):
    (∑' z:ℕ×ℕ,c*originalU06Decay851 z.1*originalU06Decay851 z.2)≤4*c:=by
  have hf (j:ℕ):Summable (fun k:ℕ=>c*originalU06Decay851 j*originalU06Decay851 k):=
    originalU06Decay851_summable.mul_left (c*originalU06Decay851 j)
  have hp:(∑' z:ℕ×ℕ,c*originalU06Decay851 z.1*originalU06Decay851 z.2)=
      ∑' j:ℕ,∑' k:ℕ,c*originalU06Decay851 j*originalU06Decay851 k:=
    (originalU06Decay851_pair_summable c hc).tsum_prod' hf
  rw [hp]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right,tsum_mul_left]
  have hd:0≤∑' n,originalU06Decay851 n:=tsum_nonneg originalU06Decay851_nonneg
  calc
    _≤(c*2)*2:=mul_le_mul (mul_le_mul_of_nonneg_left originalU06Decay851_sum_le hc)
      originalU06Decay851_sum_le hd (by positivity)
    _=4*c:=by ring
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
theorem originalU06HeatTerm851_summable (u v:S.resolution.smooth):
    Summable (fun z:ℕ×ℕ=>originalU06HeatTerm851 M z.1 z.2 u v):=by
  apply Summable.of_norm_bounded _ (originalU06Decay851_pair_summable
    (2^M.degree*(originalU06CutConstant851 M)*S.resolution.pieces.p (M.degree+2) u*S.resolution.pieces.p (M.degree+2) v) (by have hW:=(originalU06CutConstant_nonneg851 M); positivity))
  intro z
  exact originalU06HeatTerm851_bound M z.1 z.2 u v
def originalU06Origin851:S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:={
    toFun v:=∑' z:ℕ×ℕ,originalU06HeatTerm851 M z.1 z.2 u v
    map_add' v w:=by
      simp only [originalU06HeatTerm851,map_add,inner_add_right]
      exact (originalU06HeatTerm851_summable M u v).tsum_add (originalU06HeatTerm851_summable M u w)
    map_smul' c v:=by
      simp only [originalU06HeatTerm851,map_smul,inner_smul_right,smul_eq_mul,RingHom.id_apply]
      rw [tsum_mul_left] }
  map_add' u v:=by
    ext w
    simp only [originalU06HeatTerm851,map_add,inner_add_left,LinearMap.add_apply]
    exact (originalU06HeatTerm851_summable M u w).tsum_add (originalU06HeatTerm851_summable M v w)
  map_smul' c u:=by
    ext v
    simp only [originalU06HeatTerm851,map_smul,inner_smul_left,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    change (∑' z:ℕ×ℕ,(starRingEnd ℂ) c * ⟪S.resolution.pieces.piece z.1 u,
      originalU06SharpCut851 S M (max z.1 z.2) (S.resolution.pieces.piece z.2 v)⟫_ℂ)=_
    rw [tsum_mul_left]
    rfl
#print axioms XuGap.NativeSchwartz.originalU06Decay851_pair_summable
#print axioms XuGap.NativeSchwartz.originalU06HeatTerm851_summable
#print axioms XuGap.NativeSchwartz.originalU06Origin851
end XuGap.NativeSchwartz
