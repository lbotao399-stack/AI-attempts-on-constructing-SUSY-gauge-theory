import ResidualLaw.SeaAffine

/-! One common bare mass per stage for arbitrarily many finite
period lists, with all source degrees and bounded rows at once.
The bare and physical upper budgets are freely prescribed. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Matrix Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1SourceWellDefinedU01 ActualU1AdmittedPolarityU01
  ActualU1GaugeContinuityU01
set_option maxHeartbeats 2900000
set_option maxRecDepth 4900

variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n


def SeaBudget (K ε t : ℝ) : Prop :=
  t / r.spacing < ε ∧ Z t ≠ 0 ∧
  0 < (actualU1VacuumDenominator r).re ∧ (actualU1VacuumDenominator r).re ≤ (Z t).re ∧
  ∀ k (f : ℝ → r.gaugeConfig → Fin k → r.slots → ℂ),
    SeaBounded r f K → SeaClose r t ε (f 0) (f t)

theorem sea_budget (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SeaBudget r K ε t := by
  filter_upwards [self_mem_nhdsWithin,(sea_interval r K he).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (mul_pos he r.spacing_pos)).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t hp h ht h1
  have ht0 : 0 < t := hp
  obtain ⟨hL,hR⟩ := sea_lower r ht0.le h1.le
  exact ⟨(div_lt_iff₀ r.spacing_pos).mpr ht,sea_nonzero r ht0.le h1.le,hL,hR,h⟩

theorem sea_diagonal {ι : ℕ → Type} [∀ j, Finite (ι j)]
    (s : ∀ j, ι j → ActualU1FiniteRegulator)
    (K : ∀ j, ι j → ℝ) (ε : ℕ → ℝ) (positive : ∀ j, 0 < ε j)
    (limit : Tendsto ε atTop (𝓝 0)) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 0) ∧
      (∀ j, 0 < m j ∧ m j < 1 ∧ m j < ε j ∧ ∀ d, SeaBudget (s j d) (K j d) (ε j) (m j)) ∧
      (∀ d : ∀ j, ι j, Tendsto (fun j => m j / (s j (d j)).spacing) atTop (𝓝 0)) := by
  have each (j : ℕ) : ∃ t : ℝ,
      0 < t ∧ t < 1 ∧ t < ε j ∧ ∀ d, SeaBudget (s j d) (K j d) (ε j) t := by
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d, SeaBudget (s j d) (K j d) (ε j) t :=
      eventually_all.mpr fun d => sea_budget (s j d) (K j d) (positive j)
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin,h,
      (gt_mem_nhds (positive j)).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht hs he h1
    exact ⟨ht,h1,he,hs⟩
  choose m hm using each
  refine ⟨m,squeeze_zero (fun j => (hm j).1.le) (fun j => (hm j).2.2.1.le) limit,hm,?_⟩
  intro d
  exact squeeze_zero (fun j => div_nonneg (hm j).1.le (s j (d j)).spacing_pos.le)
    (fun j => ((hm j).2.2.2 (d j)).1.le) limit

#print axioms XuGap.SeaBudget
#print axioms XuGap.sea_budget
#print axioms XuGap.sea_diagonal
end XuGap
