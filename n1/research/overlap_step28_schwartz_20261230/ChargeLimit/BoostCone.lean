import ChargeLimit.BoostVolume
import ChargeLimit.VectorTube

/-! Dual action in frequency space. Real boosts preserve every
suffix cone including the zero total momentum condition. -/
noncomputable section
open Paper Filter
open scoped SchwartzMap Topology
namespace ChargeLimit.Wedge
open Physical Frames Ordered Tubes
variable {k : ℕ}

lemma allowed_boost {n : ℕ} (t : ℝ) {x : X} (hx : x ∈ allowed n) :
    L (boost t) x ∈ allowed n := by
  refine ⟨fun h => by rw [hx.1 h,map_zero],?_,by rw [quadratic]; exact hx.2.2⟩
  have hq := hx.2.2
  simp [lorentzForm,metric,Fin.sum_univ_four] at hq
  have ha : x 2 ^ 2 ≤ x 3 ^ 2 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have hb := (sq_le_sq₀ (abs_nonneg (x 2)) hx.2.1).mp (by simpa using ha)
  obtain ⟨hl,hr⟩ := abs_le.mp hb
  rw [boost_action]
  change 0 ≤ Real.cosh t * x 3 - Real.sinh t * x 2
  rw [Real.cosh_eq,Real.sinh_eq]
  linarith [mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr hr),
    mul_nonneg (Real.exp_pos (-t)).le (neg_le_iff_add_nonneg.mp hl)]

lemma cone_boost (t : ℝ) {ξ : Bundle k} (h : ξ ∈ jointCone k) :
    bundle k t ξ ∈ jointCone k := by
  intro n
  have he : tailSum k n (bundle k t ξ) = L (boost t) (tailSum k n ξ) := by
    rw [tailSum_apply,tailSum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · exact (map_zero _).symm
  rw [he]
  exact allowed_boost t (h n)

lemma exponent_boost (t : ℝ) (z : ComplexPoints k) (ξ : Bundle k) :
    exponent k (move t z) ξ = exponent k z (bundle k t ξ) := by
  rw [exponent_apply,exponent_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_four,move,motion,bundle_apply,boost_action,realAction]
  ring

lemma phase_boost (t : ℝ) {z : ComplexPoints k} {φ : 𝓢(Bundle k,ℂ)}
    (h : FitsPhase z φ) : FitsPhase (move t z) (precompose k t φ) := by
  intro ξ hξ
  have he := (bundle k t).continuous.continuousAt.eventually (h _ (cone_boost t hξ))
  filter_upwards [he] with y hy
  rw [exponent_boost,precompose_apply]
  exact hy

end ChargeLimit.Wedge
