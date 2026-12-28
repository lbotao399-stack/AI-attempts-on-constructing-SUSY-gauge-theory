import LocalBounds.Pair

/-!
# Costs of commutators on the operator and the two vacuum columns

Multiplication on the right drops out on the vacuum. In the adjoint
column the left action becomes the negative adjoint action. All
operators here are bounded.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open UniformGradient Compose
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T R : Op H} {Ω : H} {a : ℝ}

theorem Compose.pair_contract (hT : ‖T‖ ≤ 1) (hΩ : ‖Ω‖ = 1) (X : Op H) :
    ‖pair T Ω X‖ ≤ ‖X‖ := by
  have b (B : Op H) : ‖T (B Ω)‖ ≤ ‖B‖ := by
    refine (T.le_opNorm _).trans ?_
    exact (mul_le_mul hT (B.le_opNorm Ω) (norm_nonneg _) zero_le_one).trans_eq
      (by rw [hΩ,mul_one,one_mul])
  change max ‖T (X Ω)‖ ‖InnerProductSpace.toDual ℂ H (T (star X Ω))‖ ≤ ‖X‖
  rw [LinearIsometryEquiv.norm_map]
  exact max_le (b X) ((b _).trans_eq (norm_star _))

theorem Compose.bracket_norm (h : ‖R‖ ≤ a) (X : Op H) :
    ‖R * X - X * R‖ ≤ 2 * a * ‖X‖ := by
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [mul_comm ‖X‖,← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (norm_nonneg X)

theorem Compose.pair_bracket (hR : ‖R‖ ≤ a) (right : R Ω = 0) (left : star R Ω = 0)
    (move : Commute T R) (adj : Commute T (star R)) (X : Op H) :
    ‖pair T Ω (R * X - X * R)‖ ≤ a * ‖pair T Ω X‖ := by
  have l (x : H) : T (R x) = R (T x) := DFunLike.congr_fun move.eq x
  have r (x : H) : T (star R x) = star R (T x) := DFunLike.congr_fun adj.eq x
  have h₁ : T ((R * X - X * R) Ω) = R (T (X Ω)) := by
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,right,map_zero,sub_zero,l]
  have h₂ : T (star (R * X - X * R) Ω) = -star R (T (star X Ω)) := by
    rw [star_sub,star_mul,star_mul,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,left,map_zero,
      zero_sub,map_neg,r]
  let Y := R * X - X * R
  change max ‖T (Y Ω)‖ ‖InnerProductSpace.toDual ℂ H (T (star Y Ω))‖ ≤
    a * max ‖T (X Ω)‖ ‖InnerProductSpace.toDual ℂ H (T (star X Ω))‖
  unfold Y
  rw [h₁,h₂,LinearIsometryEquiv.norm_map,norm_neg,LinearIsometryEquiv.norm_map]
  apply max_le
  · exact (R.le_opNorm _).trans (mul_le_mul hR (le_max_left _ _)
      (norm_nonneg _) ((norm_nonneg R).trans hR))
  · refine ((star R).le_opNorm _).trans ?_
    rw [norm_star]
    exact mul_le_mul hR (le_max_right _ _) (norm_nonneg _) ((norm_nonneg R).trans hR)

omit [CompleteSpace H] in
theorem Compose.bracket_sum {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [NormedSpace ℂ K] (L : Op H →L[ℂ] K)
    (R : ι → Op H) (c : ι → ℂ) (X : Op H) {r A : ℝ} (hr : 0 ≤ r)
    (bound : ∑ i, ‖c i‖ ≤ A)
    (each : ∀ i, ‖L (R i * X - X * R i)‖ ≤ r * ‖L X‖) :
    ‖L (∑ i, c i • (R i * X - X * R i))‖ ≤ A * r * ‖L X‖ := by
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖c i‖ * (r * ‖L X‖) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_smul,norm_smul]
      exact mul_le_mul_of_nonneg_left (each i) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_assoc A]
      exact mul_le_mul_of_nonneg_right bound (by positivity)

theorem Compose.bracket_costs {ι : Type*} [Fintype ι]
    (R : ι → Op H) (c : ι → ℂ) (X : Op H) {b r A : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (budget : 2 * b * (∑ i, ‖c i‖) ≤ A)
    (bound : ∀ i, ‖R i‖ ≤ b * r)
    (vac : ∀ i, R i Ω = 0 ∧ star (R i) Ω = 0)
    (move : ∀ i, Commute T (R i) ∧ Commute T (star (R i))) :
    ‖∑ i, c i • (R i * X - X * R i)‖ ≤ A * r * ‖X‖ ∧
    ‖pair T Ω (∑ i, c i • (R i * X - X * R i))‖ ≤ A * r * ‖pair T Ω X‖ := by
  have cost : (∑ i, ‖c i‖) * (2 * (b*r)) ≤ A * r := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right budget hr)
    ring
  have pos : 0 ≤ 2 * (b*r) := by positivity
  constructor
  · have h := bracket_sum (ContinuousLinearMap.id ℂ (Op H)) R c X pos le_rfl
      (fun i => bracket_norm (bound i) X)
    exact h.trans (mul_le_mul_of_nonneg_right cost (norm_nonneg X))
  · have h := bracket_sum (pair T Ω) R c X pos le_rfl fun i => by
      obtain ⟨u,v⟩ := vac i
      obtain ⟨l,k⟩ := move i
      exact (pair_bracket (bound i) u v l k X).trans
        (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hb hr]) (norm_nonneg _))
    exact h.trans (mul_le_mul_of_nonneg_right cost (norm_nonneg _))

#print axioms XuGap.Compose.pair_contract
#print axioms XuGap.Compose.bracket_norm
#print axioms XuGap.Compose.pair_bracket
#print axioms XuGap.Compose.bracket_sum
#print axioms XuGap.Compose.bracket_costs
end XuGap
