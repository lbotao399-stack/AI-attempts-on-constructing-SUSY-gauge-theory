import ChargeLimit.JointSupport

/-! The Euclidean pairing with a strictly future pointing vector
is strictly positive on the nonzero closed future cone. This matches
the spatial sign already included in the frequency convention. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Tubes
open Physical

def strictFuture (x : X) : Prop := 0 < x 3 ∧ 0 < lorentzForm x x
def weakFuture (x : X) : Prop := 0 ≤ x 3 ∧ 0 ≤ lorentzForm x x
def spacePart (x : X) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => x i.castSucc

lemma space_sq (x : X) : lorentzForm x x = x 3 ^ 2 - ‖spacePart x‖^2 := by
  rw [lorentzForm_at,PiLp.norm_sq_eq_of_L2]
  simp [spacePart,Real.norm_eq_abs]

lemma split_inner (v x : X) :
    ⟪v,x⟫_ℝ = ⟪spacePart v,spacePart x⟫_ℝ + v 3 * x 3 := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_castSucc]
  simp [spacePart,mul_comm]

lemma strictFuture.gap {v : X} (hv : strictFuture v) : ‖spacePart v‖ < v 3 := by
  apply (sq_lt_sq₀ (norm_nonneg _) hv.1.le).mp
  exact sub_pos.mp ((space_sq v) ▸ hv.2 : 0 < v 3 ^ 2 - ‖spacePart v‖^2)

lemma weakFuture.bound {x : X} (hx : weakFuture x) : ‖spacePart x‖ ≤ x 3 := by
  apply (sq_le_sq₀ (norm_nonneg _) hx.1).mp
  exact sub_nonneg.mp ((space_sq x) ▸ hx.2 : 0 ≤ x 3 ^ 2 - ‖spacePart x‖^2)

lemma weakFuture.positive {x : X} (hx : weakFuture x) (hne : x ≠ 0) : 0 < x 3 := by
  refine hx.1.lt_of_ne fun he => hne ?_
  have hz := norm_le_zero_iff.mp (hx.bound.trans he.ge)
  ext i
  cases i using Fin.lastCases with
  | last => exact he.symm
  | cast i => exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hz

lemma cone_pair {v x : X} (hv : strictFuture v) (hx : weakFuture x) (hne : x ≠ 0) :
    0 < ⟪v,x⟫_ℝ := by
  rw [split_inner]
  have he := (abs_real_inner_le_norm (spacePart v) (spacePart x)).trans_lt
    ((mul_le_mul_of_nonneg_left hx.bound (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hv.gap (hx.positive hne)))
  linarith [(abs_lt.mp he).1]

lemma weak_closed_smul {x : X} (hx : weakFuture x) {t : ℝ} (ht : 0 ≤ t) :
    weakFuture (t • x) := by
  have he : lorentzForm (t • x) (t • x) = t^2 * lorentzForm x x := by
    rw [lorentzForm,lorentzForm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change metric i * (t * x i) * (t * x i) = _
    ring
  exact ⟨mul_nonneg ht hx.1,he.symm ▸ mul_nonneg (sq_nonneg t) hx.2⟩

end ChargeLimit.Tubes
