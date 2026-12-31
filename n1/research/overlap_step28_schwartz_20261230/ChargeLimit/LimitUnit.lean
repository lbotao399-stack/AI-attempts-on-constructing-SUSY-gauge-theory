import ChargeLimit.SeparatedSD
import ChargeLimit.EmptyWord

/-! Nonzero ordered readings force eventual normalization even for
a sign-indefinite integral. The short distance pair supplies such a
reading without requiring positivity at finite cutoff. -/
noncomputable section
open Paper Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ordered
open Tubes
variable {k : ℕ} {L : Regulators} {g : Test} {b : ℝ}

lemma Regulators.zero_denominator {n : ℕ} (h : L.denominator n = 0)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) : L.correlation l f n = 0 := by
  unfold denominator at h
  simp [Regulators.correlation,latticeCorrelation,expectation,h]

theorem Regulators.Converges.normalized (hc : L.Converges)
    {l : Fin k → Paper.Field} {f : 𝓢(Points k,ℂ)} (hf : TimeOrdered f)
    (hne : L.table.get l f ≠ 0) : ∀ᶠ n in atTop, L.denominator n ≠ 0 := by
  filter_upwards [(hc.limit l f hf).eventually (isOpen_ne.mem_nhds hne)] with n hn he
  exact hn (Regulators.zero_denominator he _ _)

theorem Regulators.Converges.unit (hc : L.Converges) (hr : Regular L.table)
    (hn : ∀ᶠ n in atTop, L.denominator n ≠ 0) : L.table.moment [] = 1 := by
  rw [← empty_value hr]
  apply tendsto_nhds_unique (hc.limit _ _ blank_ordered)
  apply tendsto_const_nhds.congr'
  filter_upwards [hn] with n hn
  rw [Regulators.correlation,L.order_zero,div_self hn]

theorem EuclideanEstimates.normalized (he : EuclideanEstimates L.table g b)
    (hc : L.Converges) (hg : Before g) : ∀ᶠ n in atTop, L.denominator n ≠ 0 := by
  obtain ⟨r,c,hr,_,h0,ht,_⟩ := he
  obtain ⟨j,hj⟩ := (ht.eventually (isOpen_ne.mem_nhds h0)).exists
  apply hc.normalized (l:=pairLabels) (scaled_order hg (hr j)).ordered2
  intro hz
  exact hj (by rw [pairAt,Data.euclideanPair,hz,mul_zero])

end ChargeLimit.Ordered
