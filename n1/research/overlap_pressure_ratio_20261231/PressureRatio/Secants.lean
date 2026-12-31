import PressureRatio.Weights

/-! The real slope interval is independent of the frozen weight. Use the same secant argument as RealSlopes.real_rates. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

open Recon.FamLim

theorem common_rates (g : Input X u) :
    ∃ a > 0, ∃ b > 0, ∀ j, RealBand (row X (u j)) a b := by
  obtain ⟨a,ha,B,hB⟩ := g.raw.rate
  refine ⟨a,ha,max 1 B, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro j i N x hx
  have f := at_row g j
  have bd (y : ℝ) (hy : y ∈ Ioc x X.hi) :
      a*(y-x) ≤ (X.b i N y).re - (X.b i N x).re ∧
      (X.b i N y).re - (X.b i N x).re ≤ max 1 B*(y-x) := by
    obtain ⟨l,u⟩ := hB i N x (Ioo_subset_Icc_self hx) y ⟨hx.1.le.trans hy.1.le,hy.2⟩ hy.1.le
    exact ⟨l, u.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr hy.1.le))⟩
  have d := rat_deriv f i N hx
  obtain ⟨v,hv,h⟩ := secant (B := fun y => (X.b i N y).re)
    ha hx.2 bd (f.smooth i N x hx) d
  refine ⟨v,hv,?_⟩
  rw [sensed, Model.en, logDeriv_apply, logDeriv_apply, d.deriv, h]
  simp only [Model.rat,row,sharePair,fixed,tilt]
  ring

theorem panel_rates (g : Input X u) :
    ∃ a > 0, ∃ b > 0, RealBand (panel X u) a b := by
  obtain ⟨a,ha,b,hb,k⟩ := common_rates g
  exact ⟨a,ha,b,hb,fun i N x hx => k i i N x hx⟩

end PressureRatio

#print axioms PressureRatio.common_rates
#print axioms PressureRatio.panel_rates
