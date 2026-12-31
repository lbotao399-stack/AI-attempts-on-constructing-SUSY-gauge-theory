import ChargeLimit.ContactClassification

/-! Sufficient conditions directly on the scalar field
renormalization. The power is a parameter, not a predicted anomalous
dimension. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4} {A B : ι → ℂ}
variable {m j : ℕ}

lemma moderate_of_length (hs : Cubes.Scaling l n u)
    (ha : Tendsto (fun r => ‖A r‖ * u r ^ m) l (𝓝 0))
    (hl : ∀ᶠ r in l, (((n r:ℝ)*u r)^j)⁻¹ ≤ u r) : Moderate l n u A := by
  refine ⟨⟨m,ha⟩,j*m,?_⟩
  have hv := ha.const_mul ((2:ℝ)^(j*m))
  rw [mul_zero] at hv
  refine squeeze_zero' ?_ ?_ hv
  · filter_upwards [hs.pos] with r hr
    positivity
  filter_upwards [hs.pos,hl] with r hr he
  calc
    _ = 2^(j*m) * (‖A r‖ * ((((n r:ℝ)*u r)^j)⁻¹)^m) := by
      rw [div_eq_mul_inv,mul_pow,inv_pow,inv_pow,← pow_mul]
      ring
    _ ≤ _ := by gcongr

lemma coefficient_bound (hc : IsCutoff c) (hne : i ≠ k)
    (N : ℕ+) {a : ℝ} (ha : 0 < a) (β : ℝ) (z : ℂ) (p : ℕ) :
    ‖amplitude N a β c z i k‖ * a^p ≤ (1/1000:ℝ)^2 * (‖z‖^2 * a^(4+p)) := by
  rw [amplitude,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos (measured_pos hc _ _ hne)]
  calc
    _ = measured β c (0 : Lattice N) i k * (‖z‖^2 * a^(4+p)) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (measured_le hc _ _ hne) (by positivity)

theorem Protected.mesh (h : Protected l n u c) (β : ι → ℝ) (hne : i ≠ k)
    {p : ℕ} {C : ℝ} (hz : ∀ᶠ r in l, ‖z r‖^2 * u r^(4+p) ≤ C) :
    Tendsto (fun r => ‖weight n u β c z i k r‖ * u r ^ (p+1)) l (𝓝 0) := by
  refine multiply_once h.spacing h.pos (K:=(1/1000:ℝ)^2*C) ?_
  filter_upwards [h.pos,hz] with r hr he
  exact (coefficient_bound h.cutoff hne (n r) hr (β r) (z r) p).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem Protected.engineering (h : Protected l n u c) (β : ι → ℝ) (hne : i ≠ k)
    {p : ℕ} {C : ℝ} (hz : ∀ᶠ r in l, ‖z r‖^2 * u r^(4+p) ≤ C)
    (hl : ∀ᶠ r in l, (((n r:ℝ)*u r)^j)⁻¹ ≤ u r) :
    Tendsto (subtract (distributionAt n u β c z i k) (weight n u β c z i k)) l (𝓝 0) := by
  obtain ⟨⟨_,ha⟩,⟨_,hv⟩⟩ := moderate_of_length h.toScaling (h.mesh β hne hz) hl
  exact (h.exact β z i k).subtracts h.toScaling ha hv

end ChargeLimit.Contact
