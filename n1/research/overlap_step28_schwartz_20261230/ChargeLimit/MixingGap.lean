import ChargeLimit.MixingRelative

/-! Projective comparison with a scalar denominator. The estimate is uniform even when both ratios tend to infinity in different directions. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Mixing
variable {ι : Type*} {l : Filter ι} {r x y : ι → ℂ} {s t z : ℂ}

def gap (p q : ℂ) := ‖p-q‖ / (size p * size q)

lemma compare (p q x y : ℂ) :
    size q * ‖x + p*y‖ ≤ size p * ‖x + q*y‖ + ‖p-q‖ * (‖x‖ + ‖y‖) := by
  have h₁ : ‖x + p*y‖ ≤ ‖x + q*y‖ + ‖p-q‖ * ‖y‖ := by
    rw [← norm_mul]
    exact (congrArg norm (show x + p*y = x + q*y + (p-q)*y by ring)).trans_le (norm_add_le _ _)
  have h₂ : ‖q‖ * ‖x + p*y‖ ≤ ‖p‖ * ‖x + q*y‖ + ‖p-q‖ * ‖x‖ := by
    rw [← norm_mul,← norm_mul,← norm_mul]
    exact (congrArg norm (show q*(x + p*y) = p*(x + q*y) - (p-q)*x by ring)).trans_le
      (norm_sub_le _ _)
  unfold size
  linarith

theorem stable (p q x y : ℂ) :
    ‖relative p x y‖ ≤ ‖relative q x y‖ + gap p q * (‖x‖ + ‖y‖) := by
  simp only [relative,norm_div,norm_size,gap]
  have hp := positive p
  have hq := positive q
  field_simp
  rw [mul_comm y q]
  linarith [compare p q x y]

lemma switch {p : ι → ℂ} (hx : Tendsto x l (𝓝 s)) (hy : Tendsto y l (𝓝 t))
    (hg : Tendsto (fun i => gap (p i) (r i)) l (𝓝 0))
    (hr : Tendsto (fun i => relative (r i) (x i) (y i)) l (𝓝 0)) :
    Tendsto (fun i => relative (p i) (x i) (y i)) l (𝓝 0) := by
  have ht := hr.norm.add (hg.mul (hx.norm.add hy.norm))
  rw [norm_zero,zero_mul,add_zero] at ht
  exact squeeze_zero_norm (fun i => stable _ _ _ _) ht

end ChargeLimit.Mixing
