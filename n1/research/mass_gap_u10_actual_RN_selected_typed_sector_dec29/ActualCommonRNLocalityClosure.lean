import XuGap.ActualCommonRNFieldGraphBound
import Mathlib.Analysis.SpecificLimits.Basic
noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R:UnitResolution H)

/-- Exact original finite-input graph law extends to every true rapid
vector, without assuming the new local product relation on the fiber. -/
theorem actualRNGraphLaw_zero (A:Module.End ℂ R.smooth) (s:ℕ) (K:ℝ) (hK:0≤K)
    (hB:∀ v,R.pieces.p 2 (A v)≤K*R.pieces.p s v)
    (hBand:∀ (k:ℕ) (v:H), A ⟨R.band k v,R.band_smooth k v⟩=0):A=0:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (A v:H)=0
  have hs:∀ n:ℕ,A (actualRNSmoothSlice R n v)=0:=by
    intro n
    have he:actualRNSmoothSlice R n v=∑ k∈Finset.range n,(⟨R.band k v,R.band_smooth k v⟩:R.smooth):=by
      apply Subtype.ext
      change R.slice n v=(↑(∑ k∈Finset.range n,(⟨R.band k v,R.band_smooth k v⟩:R.smooth)):H)
      simp [UnitResolution.slice,ContinuousLinearMap.sum_apply]
    rw [he,map_sum]
    simp only [hBand,Finset.sum_const_zero]
  have hBound:∀ n:ℕ,‖(A v:H)‖≤ 2*K*(R.pieces.p (s+1) v/(1+(n:ℝ))):=by
    intro n
    have he:A v=A (v-actualRNSmoothSlice R n v):=by simp [map_sub,hs n]
    rw [he]
    refine (R.norm_bound _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hB _) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (actualRNSmoothSlice_graphBound R n s v) (by positivity)
  have ht:Tendsto (fun n:ℕ=>2*K*(R.pieces.p (s+1) v/(1+(n:ℝ)))) atTop (𝓝 0):=by
    have h:=tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*K*R.pieces.p (s+1) v)
    convert h using 1 <;> simp [mul_assoc,div_eq_mul_inv,add_comm]
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto ht (Eventually.of_forall hBound)) (norm_nonneg _))

/-- Actual locality on input bands, plus the derived field graph bounds,
proves the full common-domain graded local commutator relation. -/
theorem actualRNGraphLaw_local (A B:Module.End ℂ R.smooth) (ε:ℂ)
    (M N:ℕ→ℕ) (K L:ℕ→ℝ) (hK:∀ r,0≤K r) (hL:∀ r,0≤L r)
    (hA:∀ r v,R.pieces.p r (A v)≤K r*R.pieces.p (M r) v)
    (hB:∀ r v,R.pieces.p r (B v)≤L r*R.pieces.p (N r) v)
    (hLocal:∀ k:ℕ,∀ v:H,(A*B-ε•(B*A)) (⟨R.band k v,R.band_smooth k v⟩:R.smooth)=0):
    A*B=ε•(B*A):=by
  apply sub_eq_zero.mp
  let s:=max (N (M 2)) (M (N 2))
  let cost:=K 2 * L (M 2) + ‖ε‖*L 2*K (N 2)
  apply actualRNGraphLaw_zero R _ s cost (by dsimp [cost]; exact add_nonneg (mul_nonneg (hK _) (hL _)) (mul_nonneg (mul_nonneg (norm_nonneg _) (hL _)) (hK _))) _ hLocal
  intro v
  change R.pieces.p 2 (A (B v)-ε•B (A v))≤_
  have h1:= (hA 2 (B v)).trans (mul_le_mul_of_nonneg_left (hB (M 2) v) (hK 2))
  have h2:= (hB 2 (A v)).trans (mul_le_mul_of_nonneg_left (hA (N 2) v) (hL 2))
  have h3: R.pieces.p (N (M 2)) v≤R.pieces.p s v:=by
    apply R.pieces.least
    intro k
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (Nat.cast_nonneg k):1≤1+(k:ℝ)) (Nat.le_max_left _ _)) (norm_nonneg _)).trans (R.pieces.dom s k v)
  have h4: R.pieces.p (M (N 2)) v≤R.pieces.p s v:=by
    apply R.pieces.least
    intro k
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (Nat.cast_nonneg k):1≤1+(k:ℝ)) (Nat.le_max_right _ _)) (norm_nonneg _)).trans (R.pieces.dom s k v)
  refine ((map_sub_le_add _ _ _).trans ?_)
  rw [map_smul_eq_mul]
  have he1:=h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (hL _)) (hK _))
  have he2:=h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (hK _)) (hL _))
  exact (add_le_add he1 (mul_le_mul_of_nonneg_left he2 (norm_nonneg _))).trans_eq (by dsimp [cost];ring)

#print axioms XuGap.actualRNGraphLaw_zero
#print axioms XuGap.actualRNGraphLaw_local
end XuGap
