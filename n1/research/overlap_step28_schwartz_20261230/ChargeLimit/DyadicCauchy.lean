import ChargeLimit.DyadicSlices
import ChargeLimit.LimitDistribution

/-! The test-dependent constant can grow without bound as the test
varies. Only the order of the heat estimate is used in the annular
factorization. -/
noncomputable section
open Paper Filter Complex MeasureTheory FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ}

lemma compensate {t M : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 ≤ C) (hm : 0 ≤ M) (N : ℕ) :
    t^(2*(N+1)) * (C * (t/2)⁻¹ ^ N * M) ≤ C * 2^N * M * t := by
  have he : (t/2)⁻¹ ^ N = 2^N / t^N := by rw [inv_div,div_pow]
  calc
    _ = C * 2^N * M * t^(N+1) * t := by
      rw [he,show 2*(N+1) = N + ((N+1)+1) by omega,pow_add,pow_succ t (N+1)]
      field_simp
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ ht.le ht')) ht.le

lemma bounded_fourier (a : ℝ → 𝓢(Bundle k,ℂ)) (ha : Continuous a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖(𝓕 (a (height n))).toLp 1 volume‖ ≤ M := by
  have h := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure (Bundle k))).continuous.comp
    ((fourierCLM ℂ 𝓢(Bundle k,ℂ)).continuous.comp ha)
  obtain ⟨M,hM⟩ := ((h.tendsto 0).comp height_tend).cauchySeq.isBounded_range.exists_norm_le
  exact ⟨M,(norm_nonneg _).trans (hM _ (Set.mem_range_self 0)),fun n =>
    hM _ (Set.mem_range_self n)⟩

theorem Bound.cauchy (h : Bound H N C) (φ : 𝓢(Bundle k,ℂ)) :
    CauchySeq fun n => h.partialRead n φ := by
  obtain ⟨a,ha,he⟩ := annular_decay (compact_annulus k) (annulus_vanish k) (N+1) φ
  obtain ⟨M,hm,hM⟩ := bounded_fourier a ha
  have hc := h.nonneg
  apply cauchySeq_of_le_geometric (1/2) (C*2^N*M) (by norm_num)
  intro n
  let t := height (n+1)
  have ht := height_pos (n+1)
  have ht' := height_le (n+1)
  have hb := h.norm_smear (vertical_tube k ht) (𝓕 (a t)) (h.ray ht ht')
  rw [dist_comm,dist_eq_norm,h.difference,he,map_smul,norm_smul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left (hM _)
    (by positivity))) (by positivity)).trans ?_
  refine (compensate ht ht' hc hm N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) (by positivity)

theorem Bound.boundary (h : Bound H N C) :
    ∃ F : Functional k, ∀ φ, Tendsto (fun n => h.partialRead n φ) atTop (𝓝 (F φ)) :=
  limit_distribution _ h.cauchy

end ChargeLimit.Heat
