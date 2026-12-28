import XuGap.ActualCanonicalSeparatedTerm
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
def actualCanonicalDecay (n:ℕ):ℝ:=1/(1+(n:ℝ))^2
set_option maxHeartbeats 1000000 in
theorem actualCanonicalDecay_summable:Summable actualCanonicalDecay:=by
  unfold actualCanonicalDecay
  have h:Summable (fun k:ℕ=>1/((k:ℝ)+1)^2):=by
    simpa [Nat.cast_add] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ)))
  exact h.congr (fun k=>by rw [add_comm (k:ℝ)])
theorem actualCanonicalDecay_nonneg (n:ℕ):0≤actualCanonicalDecay n:=by unfold actualCanonicalDecay;positivity
theorem actualCanonicalDecay_sum_le:(∑' n,actualCanonicalDecay n)≤2:=by
  apply Real.tsum_le_of_sum_range_le actualCanonicalDecay_nonneg
  intro n
  simpa [actualCanonicalDecay] using (band_series (C:=1) (by norm_num) n)
theorem actualCanonicalDecay_pair_summable (c:ℝ) (hc:0≤c):
    Summable (fun u:ℕ×ℕ=>c*actualCanonicalDecay u.1*actualCanonicalDecay u.2):=by
  exact (actualCanonicalDecay_summable.mul_left c).mul_of_nonneg actualCanonicalDecay_summable
    (fun n=>mul_nonneg hc (actualCanonicalDecay_nonneg n)) actualCanonicalDecay_nonneg
set_option maxHeartbeats 1000000 in
theorem actualCanonicalDecay_pair_sum_le (c:ℝ) (hc:0≤c):
    (∑' z:ℕ×ℕ,c*actualCanonicalDecay z.1*actualCanonicalDecay z.2)≤4*c:=by
  have hf (j:ℕ):Summable (fun k:ℕ=>c*actualCanonicalDecay j*actualCanonicalDecay k):=
    actualCanonicalDecay_summable.mul_left (c*actualCanonicalDecay j)
  have hp:(∑' z:ℕ×ℕ,c*actualCanonicalDecay z.1*actualCanonicalDecay z.2)=
      ∑' j:ℕ,∑' k:ℕ,c*actualCanonicalDecay j*actualCanonicalDecay k:=
    (actualCanonicalDecay_pair_summable c hc).tsum_prod' hf
  rw [hp]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right,tsum_mul_left]
  have hd:0≤∑' n,actualCanonicalDecay n:=tsum_nonneg actualCanonicalDecay_nonneg
  calc
    _≤(c*2)*2:=mul_le_mul (mul_le_mul_of_nonneg_left actualCanonicalDecay_sum_le hc)
      actualCanonicalDecay_sum_le hd (by positivity)
    _=4*c:=by ring
variable {H J:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} {m:ℕ} {C:ℝ} {b:ContDiffBump (0:ℝ)}
 {T:SeparatedFields J S.resolution.pieces m C b} {l:List J}
 (W:ActualCanonicalSeparatedFamily S T l)
omit [CompleteSpace H] in
theorem actualCanonicalTerm_summable (u v:S.resolution.smooth):
    Summable (fun z:ℕ×ℕ=>actualCanonicalTerm W z.1 z.2 u v):=by
  apply Summable.of_norm_bounded _ (actualCanonicalDecay_pair_summable
    (2^W.degree*W.const*S.resolution.pieces.p (W.degree+2) u*S.resolution.pieces.p (W.degree+2) v) (by have hW:=W.nonneg; positivity))
  intro z
  exact actualCanonicalTerm_bound W z.1 z.2 u v
def actualCanonicalReadZero:S.resolution.smooth→ₗ⋆[ℂ]S.resolution.smooth→ₗ[ℂ]ℂ where
  toFun u:={
    toFun v:=∑' z:ℕ×ℕ,actualCanonicalTerm W z.1 z.2 u v
    map_add' v w:=by
      simp only [actualCanonicalTerm,map_add,inner_add_right]
      exact (actualCanonicalTerm_summable W u v).tsum_add (actualCanonicalTerm_summable W u w)
    map_smul' c v:=by
      simp only [actualCanonicalTerm,map_smul,inner_smul_right,smul_eq_mul,RingHom.id_apply]
      rw [tsum_mul_left] }
  map_add' u v:=by
    ext w
    simp only [actualCanonicalTerm,map_add,inner_add_left,LinearMap.add_apply]
    exact (actualCanonicalTerm_summable W u w).tsum_add (actualCanonicalTerm_summable W v w)
  map_smul' c u:=by
    ext v
    simp only [actualCanonicalTerm,map_smul,inner_smul_left,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    change (∑' z:ℕ×ℕ,(starRingEnd ℂ) c * ⟪S.resolution.pieces.piece z.1 u,
      W.U (max z.1 z.2) (S.resolution.pieces.piece z.2 v)⟫_ℂ)=_
    rw [tsum_mul_left]
    rfl
#print axioms XuGap.actualCanonicalDecay_summable
#print axioms XuGap.actualCanonicalDecay_nonneg
#print axioms XuGap.actualCanonicalDecay_sum_le
#print axioms XuGap.actualCanonicalDecay_pair_summable
#print axioms XuGap.actualCanonicalDecay_pair_sum_le
#print axioms XuGap.actualCanonicalTerm_summable
#print axioms XuGap.actualCanonicalReadZero
end XuGap
