import ChargeLimit.ContactDistribution

/-! What is, and is not, determined in this fixed channel. The
normalizations below make no assertion about other channels. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Filter Ordered
open scoped SchwartzMap Topology

variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {u β : ι → ℝ} {z : ι → ℂ}
variable {c : SU2 → ℝ} {i k : Fin 4}

lemma scalar_grade (z : ℂ) : Graded (z • (1:MatrixZ)) := by
  intro p q h
  rw [Matrix.smul_apply,id_graded p q h,smul_zero]

theorem prescribe (N : ℕ+) {a : ℝ} (ha : 0 < a) (β : ℝ)
    (hc : IsCutoff c) (hne : i ≠ k) (b : ℂ) :
    ∃ z, amplitude N a β c z i k = b := by
  have h := measured_pos hc β (0 : Lattice N) hne
  have hn : (a:ℂ)^4 * (measured β c (0 : Lattice N) i k : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne'))
      (Complex.ofReal_ne_zero.mpr h.ne')
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (b /
    ((a:ℂ)^4 * (measured β c (0 : Lattice N) i k : ℂ))) (n:=2) (by decide)
  exact ⟨w,by rw [amplitude,mul_assoc,hw,div_mul_cancel₀ _ hn]⟩

variable (h : Protected l n u c)
include h

theorem Protected.small (hne : i ≠ k)
    (hz : Tendsto (fun r => z r ^ 2 * (u r:ℂ)^4) l (𝓝 0)) (f : 𝓢(Points 2,ℂ)) :
    Tendsto (sequence n u β c z i k f) l (𝓝 0) := by
  have hb : Tendsto (weight n u β c z i k) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he := hz.norm.mul_const ((1/1000:ℝ)^2)
    rw [norm_zero,zero_mul] at he
    refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) he
    rw [weight,amplitude,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (measured_pos h.cutoff _ _ hne)]
    exact mul_le_mul_of_nonneg_left (measured_le h.cutoff _ _ hne) (norm_nonneg _)
  simpa only [zero_mul] using h.distribution hb f

theorem Protected.unscaled (β : ι → ℝ) (hne : i ≠ k) (f : 𝓢(Points 2,ℂ)) :
    Tendsto (fun r => latticeCorrelation (N:=n r) (u r) (β r) c 1 (doublet i k) f)
      l (𝓝 0) := by
  have ht : Tendsto (fun r => (1:ℂ)^2 * (u r:ℂ)^4) l (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp h.spacing).pow 4)
  apply (h.small (β:=β) (z:=fun _ => 1) hne ht f).congr
  intro r
  change latticeCorrelation (N:=n r) _ _ _ ((1:ℂ) • (1:MatrixZ)) _ _ = _
  rw [one_smul]

theorem Protected.realize (β : ι → ℝ) (hne : i ≠ k) (b : ℂ) :
    ∃ z : ι → ℂ, (∀ r, Graded (z r • (1:MatrixZ))) ∧
      ∀ f, Tendsto (sequence n u β c z i k f) l (𝓝 (b * trace f)) := by
  let z := fun r : ι => if hr : 0 < u r then
    (prescribe (n r) hr (β r) h.cutoff hne b).choose else 0
  refine ⟨z,fun r => scalar_grade _,fun f => h.distribution ?_ f⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.pos] with r hr
  simp only [weight,z,dif_pos hr]
  exact (prescribe (n r) hr (β r) h.cutoff hne b).choose_spec.symm

end ChargeLimit.Contact
