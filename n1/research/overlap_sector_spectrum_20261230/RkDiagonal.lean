import RkMeasure

/-! One subsequence for a countable family of nonnegative errors. -/
noncomputable section
open MeasureTheory Filter Topology
namespace SectorRank
variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable [Countable J]

theorem common_errors {e : J → ℕ → Ω → ℝ}
    (a : ∀ i q, Integrable (e i q) μ) (b : ∀ i q ω, 0 ≤ e i q ω)
    (l : ∀ i, Tendsto (fun q => ∫ ω, e i q ω ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun k => e i (σ k) ω) atTop (𝓝 0) := by
  classical
  obtain ⟨s,_,hs⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset J)
  let u (n q : ℕ) (ω : Ω) := ∑ i ∈ s n, e i q ω
  have pos (n q : ℕ) (ω : Ω) : 0 ≤ u n q ω :=
    Finset.sum_nonneg fun i _ => b i q ω
  have bound (n : ℕ) : Tendsto (fun q => ∫ ω, u n q ω ∂μ) atTop (𝓝 0) := by
    have base := tendsto_finset_sum (s n) (fun i _ => l i)
    simp only [Finset.sum_const_zero] at base
    exact base.congr fun q => (integral_finset_sum (s n) (fun i _ => a i q)).symm
  have choose (n : ℕ) : ∃ q, n ≤ q ∧ (∫ ω, u n q ω ∂μ) < (1/2 : ℝ) ^ n :=
    ((eventually_ge_atTop n).and ((bound n).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (1/2 : ℝ) ^ n)))).exists
  choose q ge small using choose
  have vanish : Tendsto (fun n => ∫ ω, u n (q n) ω ∂μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num))
      (fun n => integral_nonneg (pos n _)) (fun n => (small n).le)
  have inMeasure := to_measure (e := fun n => u n (q n))
    (fun n => integrable_finset_sum _ (fun i _ => a i _)) (fun n => pos n _) vanish
  obtain ⟨ρ,hρ,h⟩ := inMeasure.exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hστ⟩ := strictMono_subseq_of_id_le
    (u := q ∘ ρ) (fun n => (hρ.id_le n).trans (ge _))
  refine ⟨(q ∘ ρ) ∘ τ, hστ, ?_⟩
  filter_upwards [h] with ω lim
  intro i
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lim.comp hτ.tendsto_atTop) (Eventually.of_forall fun n => b i _ _)
  have mem := (hs.comp (hρ.comp hτ).tendsto_atTop).eventually
    (eventually_ge_atTop ({i} : Finset J))
  filter_upwards [mem] with n hn
  exact Finset.single_le_sum (f := fun j => e j (q (ρ (τ n))) ω)
    (fun j _ => b j _ _) (hn (Finset.mem_singleton_self i))

#print axioms SectorRank.common_errors
end SectorRank
