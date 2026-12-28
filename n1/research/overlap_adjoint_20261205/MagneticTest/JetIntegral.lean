import JetCharge

/-!
# Common unmarked and two-source estimates under one tag integration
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

structure JointTags (z : Chain b.side S.n) (K : ℕ) (d : ℝ) where
  Ω : Type
  space : MeasurableSpace Ω
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  M : ℝ
  chosen : Real.exp (M*(S.n:ℝ)^4) ≤ S.upper
  term : Config S.n → Ω → ℕ → TaggedJet S.n
  control : ∀ᵐ V ∂linkMeasure S.n, ∀ᵐ i ∂μ, ∀ k,
    Nonempty (AtSites (term V i k).toTagged M) ∧
    (term V i k).series.extra + extraHits (term V i k).gas (term V i k).members ≤ d
  integrable : ∀ᵐ V ∂linkMeasure S.n, ∀ k,
    Integrable (fun i => (term V i k).emptyRead k) μ ∧
    Integrable (fun i => (term V i k).pairRead k) μ
  original : ∀ᵐ V ∂linkMeasure S.n,
    Tendsto (fun k => ∫ i, (term V i k).emptyRead k ∂μ) atTop (𝓝 (atTerminal z b.vac V)) ∧
    Tendsto (fun k => ∫ i, (term V i k).pairRead k ∂μ) atTop (𝓝 (atTerminal z (b.pair K) V))

variable {d : ℝ} (t : JointTags z K d)

def JointTags.empty (t : JointTags z K d) : VacuumTags z where
  Ω := t.Ω
  space := t.space
  μ := t.μ
  prob := t.prob
  M := t.M
  chosen := t.chosen
  term := fun V i k => (t.term V i k).toTagged
  localCost := by
    letI := t.space
    filter_upwards [t.control] with V a
    filter_upwards [a] with i a
    exact fun k => (a k).1
  original := by
    letI := t.space
    filter_upwards [t.original] with V h
    simpa only [empty_same] using h.1

include t in
theorem pair_ceiling_ae :
    ∀ᵐ V ∂linkMeasure S.n, atTerminal z (b.pair K) V ≤ S.upper * Real.exp d := by
  letI := t.space
  letI := t.prob
  filter_upwards [t.control,t.original] with V h f
  apply le_of_tendsto f.2
  refine Eventually.of_forall fun k => le_trans (le_abs_self _) ?_
  rw [←Real.norm_eq_abs]
  have a : ∀ᵐ i ∂t.μ, ‖(t.term V i k).pairRead k‖ ≤ S.upper * Real.exp d := by
    filter_upwards [h] with i a
    rw [Real.norm_eq_abs]
    exact (pair_absolute (t := t.term V i k) (a k).1.some (a k).2 k).trans
      (mul_le_mul_of_nonneg_right t.chosen (Real.exp_pos _).le)
  simpa using norm_integral_le_of_norm_le_const a

include t in
theorem pair_ceiling : (b.pair K).compensated ≤ S.upper * Real.exp d := by
  rw [←terminal_original z (b.pair K)]
  simpa using integral_mono_ae (terminal_integrable z (b.pair K)) (integrable_const _)
    (pair_ceiling_ae t)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pair_ceiling_ae
#print axioms XuGap.MagneticGrid.pair_ceiling
