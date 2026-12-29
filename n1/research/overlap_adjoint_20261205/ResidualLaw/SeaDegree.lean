import ResidualLaw.SeaBall

/-! One radius at each regulator for every degree and every pair of
bounded nearby words. Source degrees exceeding the slot count vanish. -/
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


def SeaClose (t ε : ℝ) {k : ℕ} (f g : r.gaugeConfig → Fin k → r.slots → ℂ) : Prop :=
  ‖expectation r.beta t k g - actualU1SourceFunctional r ⟨k,f⟩‖ ≤
    (∫ U, ‖sea_density r t U (g U) - sea_density r 0 U (f U)‖ ∂μ) ∧
  (∫ U, ‖sea_density r t U (g U) - sea_density r 0 U (f U)‖ ∂μ) < ε

theorem SeaClose.ratio {t ε : ℝ} {k : ℕ} {f g : r.gaugeConfig → Fin k → r.slots → ℂ}
    (h : SeaClose r t ε f g) :
    ‖expectation r.beta t k g - actualU1SourceFunctional r ⟨k,f⟩‖ < ε :=
  h.1.trans_lt h.2

theorem sea_above {k : ℕ} (hk : slotCount r.geometry.n < k)
    (t : ℝ) (U : r.gaugeConfig) (f : Fin k → r.slots → ℂ) :
    sea_density r t U f = 0 := by
  have h : k ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) hk).ne'
  simp [sea_density,fieldWord,orderedWord,h,not_le.mpr hk]

def SeaRadius (K ε d : ℝ) (k : ℕ) : Prop :=
  ∀ (t : ℝ), |t| < d → ∀ f g : r.gaugeConfig → Fin k → r.slots → ℂ,
    (∀ U, gaugeDensity r.beta U ≠ 0 → ‖f U‖ ≤ K ∧ ‖g U - f U‖ < d) →
    Integrable (fun U => sea_density r 0 U (f U)) μ →
    Integrable (fun U => sea_density r t U (g U)) μ →
    SeaClose r t ε f g

theorem sea_all_degrees (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝 0, ∀ k, SeaRadius r K ε d k := by
  have h : ∀ᶠ d : ℝ in 𝓝 0, ∀ k ∈ Finset.range (slotCount r.geometry.n + 1),
      SeaRadius r K ε d k := by
    apply (eventually_all_finset _).mpr
    intro k _
    obtain ⟨δ,hδ,hd⟩ := sea_ball r (k:=k) K he
    filter_upwards [gt_mem_nhds hδ] with d hd'
    intro t ht f g hfg hf hg
    exact hd t (ht.trans hd') f g (fun U hu =>
      ⟨(hfg U hu).1,(hfg U hu).2.trans hd'⟩) hf hg
  filter_upwards [h] with d hd
  intro k
  by_cases hk : slotCount r.geometry.n < k
  · intro t _ f g _ _ _
    unfold SeaClose
    change ‖expectation r.beta t k g - expectation r.beta 0 k f‖ ≤ _ ∧ _
    rw [← sea_density_integral,← sea_density_integral]
    simp [sea_above r hk,he]
  · exact hd k (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt hk)))

#print axioms XuGap.SeaClose
#print axioms XuGap.SeaClose.ratio
#print axioms XuGap.sea_above
#print axioms XuGap.SeaRadius
#print axioms XuGap.sea_all_degrees
end XuGap
