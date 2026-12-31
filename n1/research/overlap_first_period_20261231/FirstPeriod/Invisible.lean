import FirstPeriod.Renormalize

/-! An eventually zero cost on each retained row does not change any limiting input there. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem change_sign {D : ℕ → ℕ → ℝ}
    (eventual : ∀ᶠ i in atTop, ∀ᶠ N in atTop, D i N = 0)
    (h : Energy.EnergyNonneg S) : Energy.EnergyNonneg (changeDisk S D) := by
  intro B ε hε
  filter_upwards [eventual, h B ε hε] with i hi hat
  intro δ hδ c hc H r t a
  refine hat δ hδ c hc H r t ⟨a.pos, ?_, a.ratio, a.energy⟩
  apply a.vacuum.congr'
  filter_upwards [hc.tendsto_atTop.eventually hi] with n hn
  simp only [changeDisk, hn, add_zero]

theorem change_point {D : ℕ → ℕ → ℝ} {d : ℕ}
    (eventual : ∀ i, ∀ᶠ N in atTop, D (i*d) N = 0)
    (h : PointFloor S d) : PointFloor (changeDisk S D) d := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun i => ?_⟩
  filter_upwards [eventual i, hA i] with N hz hn
  obtain ⟨y, hy, b⟩ := hn
  refine ⟨y, hy, ?_⟩
  simpa only [changeDisk, hz, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
    Disk.L] using b

theorem change_six {D : ℕ → ℕ → ℝ} (h : ∀ i N, 0 ≤ D i N)
    (tail : ∀ᶠ i in atTop, ∀ᶠ N in atTop, D i N = 0)
    (keep : ∀ i, ∀ᶠ N in atTop, D (i*(l*K)) N = 0)
    (a : Six S l K C₁) : Six (changeDisk S D) l K C₁ :=
  ⟨change_bound h a.bound, change_twist h a.twist, change_point keep a.point,
    a.coupling, a.shift, change_sign tail a.sign⟩

end FirstPeriod

#print axioms FirstPeriod.change_sign
#print axioms FirstPeriod.change_point
#print axioms FirstPeriod.change_six
