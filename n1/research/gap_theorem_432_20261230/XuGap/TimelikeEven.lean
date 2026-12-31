import XuGap.ChargeSpectrum
import XuGap.VacuumVariation

/-!
# Strict even estimate with both inner variations at fixed relative transfer
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {A : ℝ → Momentum → H →L[ℂ] H} {P : ℝ → H →L[ℂ] H}
    {Ω : H} {j s : ℝ}

structure TimelikeEven (P : ℝ → H →L[ℂ] H) (Ω : H) (j : ℝ) (v : Momentum)
    (A : ℝ → Momentum → H →L[ℂ] H) where
  Q : ℝ → H →L[ℂ] H
  bar : ℝ → H →L[ℂ] H
  L : ℝ → H →L[ℂ] H
  mixed : ∀ E, 0 < E → Q E * bar E + bar E * Q E = (2:ℂ) • L E
  bound : ∀ E, 0 < E → ‖Q E‖ ≤ 2*√E ∧ ‖bar E‖ ≤ 2*√E
  zero : ∀ E, 0 < E → Q E Ω = 0 ∧ bar E Ω = 0
  preserve : ∀ E, 0 < E → Commute (P E) (Q E) ∧ Commute (P E) (bar E)
  deriv : ∀ E, 0 < E → E ≤ 1 → ∀ x,
    HasLineDerivAt ℝ (A E) (translationAction (L E) (A E x)) x v
  innerQ : TimelikeOdd P Ω (j+1/2) (fun E x => bandAct (Q E) false (A E x))
  innerBar : TimelikeOdd P Ω (j+1/2) (fun E x => bandAct (bar E) false (A E x))

variable {v : Momentum}

theorem TimelikeEven.shell (a : TimelikeEven P Ω j v A)
    (ha : ∀ E, 0 < E → E ≤ 1 → RegularBand (A E))
    (χ : CompactTransfer) (hv : ∀ k ∈ tsupport χ.f, ⟪k,v⟫_ℝ ≠ 0) (hs : 0 < s) :
    Tendsto (fun E => ‖P E (shellRead χ.test (s*E) (A E) Ω)‖ / E^(j+1)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨d,hd,_⟩ := patch_divide χ v hv
  have hu := a.innerBar.shell (fun E he he' => (ha E he he').act _ _) d (fun E => s*E)
  have hw := a.innerQ.shell (fun E he he' => (ha E he he').act _ _) d (fun E => s*E)
  have h := (hu.add hw).div_const s
  rw [add_zero,zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with E he
    change 0 < E at he
    positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with E he he'
  change 0 < E at he
  obtain ⟨hq,hb⟩ := a.bound E he
  obtain ⟨hz,hz'⟩ := a.zero E he
  obtain ⟨hc,hc'⟩ := a.preserve E he
  exact vacuum_even_scale he hs j (vacuum_even_bound (ha E he (le_of_lt he'))
    (a.mixed E he) (mul_pos hs he) (a.deriv E he (le_of_lt he')) hq hb hz hz' hc hc' hd)

end XuGap
