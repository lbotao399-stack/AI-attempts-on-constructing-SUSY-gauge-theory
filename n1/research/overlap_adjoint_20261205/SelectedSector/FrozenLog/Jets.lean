import FrozenLog.Support

/-! Bundle simultaneous physical inputs using the maximum norm. Rescaling a direction by the inverse coupling consumes exactly its single small factor in every positive order. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

open HeldChart (speed)
open WickJets (priced)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B D P Q : ℝ} {f : E → F} {g : E → G}

theorem pair (v : speed K x t D f) (w : speed K x t D g) :
    speed K x t D (fun y => (f y,g y)) := by
  refine ⟨v.1.prodMk w.1,fun i lo hi => ?_⟩
  have h : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [iteratedFDeriv_prodMk v.1.contDiffAt w.1.contDiffAt h,ContinuousMultilinearMap.opNorm_prod]
  exact max_le (v.2 i lo hi) (w.2 i lo hi)

theorem unscale (ht : 0 < t) (v : speed K x t D f) :
    speed K x 1 D (t⁻¹ • f) := by
  refine ⟨v.1.const_smul _,fun i lo hi => ?_⟩
  have h : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [iteratedFDeriv_const_smul_apply (v.1.of_le h).contDiffAt,norm_smul,
    Real.norm_eq_abs,abs_inv,abs_of_pos ht,one_mul,inv_mul_le_iff₀ ht]
  exact v.2 _ lo hi

theorem scaled (ht : 0 ≤ t) (v : priced K x D P f) : priced K x D (t*P) (t • f) := by
  refine ⟨v.1.const_smul _,fun i hi => ?_⟩
  have h : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [iteratedFDeriv_const_smul_apply (v.1.of_le h).contDiffAt,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg ht,mul_left_comm _ t P]
  exact mul_le_mul_of_nonneg_left (v.2 i hi) ht

theorem multiply {u : E → ℝ} (v : priced K x A P u) (w : priced K x B Q f) :
    priced K x (A+B) (P*Q) (fun y => u y • f y) := by
  refine ⟨v.1.fun_smul w.1,fun j hj => ?_⟩
  have h : (j : WithTop ℕ∞) ≤ K := by exact_mod_cast hj
  refine (norm_iteratedFDeriv_smul_le v.1 w.1 x h).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have e := v.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj)
  have k := w.2 (j-i) ((Nat.sub_le _ _).trans hj)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (j.choose i))) k
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans e))).trans_eq
    (by ring)

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.pair
#print axioms XuGap.FrozenLog.unscale
#print axioms XuGap.FrozenLog.scaled
#print axioms XuGap.FrozenLog.multiply
