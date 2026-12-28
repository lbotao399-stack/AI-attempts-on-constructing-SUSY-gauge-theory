import XuGap.SmoothDomain

/-!
# Independence of the smooth domain from the energy unit

Use only an upper relation for the output index on nonempty
intersections. The overlap count need not be uniform as E goes to zero.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {R T : UnitResolution H} {C : ℝ}

theorem UnitResolution.weigh_overlap (hc : 0 ≤ C) (u : T.smooth)
    (h : ∀ j k : ℕ, 1 + (j:ℝ) ≤ C * (1+k) ∨ R.band j * T.band k = 0)
    (p j k : ℕ) :
    (1+(j:ℝ))^p * ‖R.band j (T.band k u)‖ ≤
      (C^p * T.pieces.p (p+2) u) * (1 / (1+(k:ℝ))^2) := by
  have hn := apply_nonneg (T.pieces.p (p+2)) u
  rcases h j k with he|he
  · have hl : ‖R.band j (T.band k u)‖ ≤ ‖T.band k u‖ :=
      ((R.band j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (R.contract j))
    have hd : (1+(k:ℝ))^(p+2) * ‖T.band k u‖ ≤ T.pieces.p (p+2) u :=
      T.pieces.dom (p+2) k u
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) he p) hl (norm_nonneg _)
      (by positivity)).trans ?_
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ C^p))
    rw [pow_add]
    ring
  rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.zero_apply,norm_zero,mul_zero]
  positivity

theorem UnitResolution.compare (hc : 0 ≤ C)
    (h : ∀ j k : ℕ, 1 + (j:ℝ) ≤ C * (1+k) ∨ R.band j * T.band k = 0) :
    T.smooth ≤ R.smooth := by
  intro x hx
  let u : T.smooth := ⟨x,hx⟩
  intro p
  refine ⟨2 * (C^p * T.pieces.p (p+2) u),fun j => ?_⟩
  apply le_of_tendsto (((R.band j).continuous.continuousAt.tendsto.comp
    (T.exhaustive x)).norm.const_mul ((1+(j:ℝ))^p))
  refine Eventually.of_forall (fun n => ?_)
  simp only [Function.comp_apply,map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun k _ => UnitResolution.weigh_overlap hc u h p j k)).trans
    (band_series (mul_nonneg (by positivity) (apply_nonneg _ _)) n)

#print axioms XuGap.UnitResolution.weigh_overlap
#print axioms XuGap.UnitResolution.compare

end XuGap
