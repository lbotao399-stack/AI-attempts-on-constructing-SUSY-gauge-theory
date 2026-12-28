import HeldWord

/-!
# A uniform upper bound from the tagged representation over all links
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}

structure VacuumTags (z : Chain b.side S.n) where
  Ω : Type
  space : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  M : ℝ
  chosen : Real.exp (M*(S.n:ℝ)^4) ≤ S.upper
  term : Config S.n → Ω → ℕ → Tagged S.n
  localCost : ∀ᵐ V ∂linkMeasure S.n, ∀ᵐ i ∂μ, ∀ k,
    Nonempty (AtSites (term V i k) M)
  original : ∀ᵐ V ∂linkMeasure S.n,
    Tendsto (fun k => ∫ i, (term V i k).read k ∂μ) atTop (𝓝 (atTerminal z b.vac V))

theorem vacuum_ceiling_ae (t : VacuumTags z) :
    ∀ᵐ V ∂linkMeasure S.n, atTerminal z b.vac V ≤ S.upper := by
  letI := t.space
  letI := t.prob
  filter_upwards [t.localCost,t.original] with V h f
  apply le_of_tendsto f
  refine Eventually.of_forall fun k => le_trans (le_abs_self _) ?_
  rw [←Real.norm_eq_abs]
  have a : ∀ᵐ i ∂t.μ, ‖(t.term V i k).read k‖ ≤ S.upper := by
    filter_upwards [h] with i a
    rw [Real.norm_eq_abs]
    exact (tagged_read _ _).trans ((Real.exp_le_exp.mpr (price_by_site (a k).some)).trans t.chosen)
  simpa using norm_integral_le_of_norm_le_const a

theorem vacuum_ceiling (t : VacuumTags z) : b.vac.compensated ≤ S.upper := by
  rw [←terminal_original z b.vac]
  simpa using integral_mono_ae (terminal_integrable z b.vac) (integrable_const S.upper)
    (vacuum_ceiling_ae t)

theorem original_margin (H : Held v w b z) (t : VacuumTags z) :
    0 < quotientBound S ∧ quotientBound S ≤ b.quotient (3^p.j) :=
  ⟨price_positive S,(price_le _ _ v.terminal.chart).trans (held_ratio H (vacuum_ceiling t))⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuum_ceiling_ae
#print axioms XuGap.MagneticGrid.vacuum_ceiling
#print axioms XuGap.MagneticGrid.original_margin
