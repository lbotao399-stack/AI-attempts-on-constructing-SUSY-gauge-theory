import MeshCompact

/-!
# Determination of the local coefficient by a single nonzero measured pair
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
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
set_option synthInstance.maxHeartbeats 200000
open Metric
open scoped Classical
variable {f g : MagCoord → ℝ} {z₀ : MagCoord × MagCoord}
    {k : ℕ → MagCoord × MagCoord → ℂ}

variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l₀ : Filter α} {P : Separated I E} {M : MovingProbes P l₀}
    [l₀.NeBot] (a₀ : CoverMotion M atTop k) (T : AtCenters L k) (hz : z₀ ∈ offPeriods)
    (U : Sampler f) (V : Sampler g) (sep : tsupport f ×ˢ tsupport g ⊆ offPeriods)
include a₀ T hz sep in
theorem anchor_value (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f) (pg : isPeriodic g)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (pos : 0 < profileMass S f * profileMass S g)
    (u : ℝ) (b : Tendsto (fun t => testPair (L.stage t) f g) inOrder (𝓝 u)) :
    Tendsto (fun m => k m z₀) atTop (𝓝 ((u/(profileMass S f * profileMass S g):ℝ):ℂ)) := by
  obtain ⟨U⟩ := sampler_exists cf
  obtain ⟨V⟩ := sampler_exists cg
  have h (j : Bool) := sampled_limit U V S j cf cg pf pg
  have q (j : Bool) := (h j).eventually (lt_mem_nhds pos)
  have e := sampled_values L a₀ T hz U V sep
  have w : ∀ᶠ m in atTop, u / sampledMass S U V true m ≤ (k m z₀).re ∧
      (k m z₀).re ≤ u / sampledMass S U V false m ∧ (k m z₀).im = 0 := by
    filter_upwards [e,q true,q false] with m hm y n
    have l := le_of_tendsto_of_tendsto' (hm false).1 b
      (fun t => (sampled_bounds U V pf pg hf hg m (L.stage t)).1)
    have r := le_of_tendsto_of_tendsto' b (hm true).1
      (fun t => (sampled_bounds U V pf pg hf hg m (L.stage t)).2)
    exact ⟨(div_le_iff₀ y).mpr r,(le_div_iff₀ n).mpr l,
      (mul_eq_zero.mp (hm true).2).resolve_right (ne_of_gt y)⟩
  have t : Tendsto (fun m => (k m z₀).re) atTop (𝓝 (u/(profileMass S f * profileMass S g))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds.div (h true) pos.ne') (tendsto_const_nhds.div (h false) pos.ne')
      (w.mono fun _ h => h.1) (w.mono fun _ h => h.2.1)
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp t).congr'
  filter_upwards [w] with m hm
  exact Complex.ext rfl hm.2.2.symm

theorem spanning_away (K : ℕ) :
    tsupport (unitProbe K 0) ×ˢ tsupport (unitProbe K π) ⊆ offPeriods := by
  have h (r : ℝ) : tsupport (unitProbe K r) ⊆
      {y : MagCoord | 1 ≤ 4 * cos (y 0 * K * (2*π) + r)} := by
    apply closure_minimal _ (isClosed_le continuous_const
      (continuous_const.mul (Real.continuous_cos.comp
        ((((continuous_apply 0).mul continuous_const).mul continuous_const).add continuous_const))))
    intro y hy
    change 1 ≤ 4 * cos (y 0 * K * (2*π) + r)
    by_contra! e
    exact hy (smoothTransition.zero_of_nonpos (by linarith))
  rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨j,e⟩
  have a : 1 ≤ 4*cos (x 0*K*(2*π)+0) := h 0 hx
  have b : 1 ≤ 4*cos (y 0*K*(2*π)+π) := h π hy
  have e₀ : (j 0:ℝ) = x 0 - y 0 := congrFun e 0
  rw [add_zero,show x 0*K*(2*π) = y 0*K*(2*π)+(↑(j 0*(K:ℤ)):ℝ)*(2*π) by
    push_cast; rw [e₀]; ring, cos_add_int_mul_two_pi] at a
  rw [cos_add_pi] at b
  linarith

theorem winding_mass (S : MagneticScales) (K : ℕ) :
    profileMass S (unitProbe K 0)*profileMass S (unitProbe K π) = profiles S K := by
  unfold profileMass profiles total
  ring

include a₀ T hz in
theorem winding_anchor :
    Tendsto (fun m => k m z₀) atTop (𝓝 ((L.value / profiles S (3^p.j):ℝ):ℂ)) := by
  rw [←winding_mass]
  apply anchor_value L a₀ T hz (spanning_away _) (unit_continuous _ _) (unit_continuous _ _)
    (unit_periodic _ _) (unit_periodic _ _) (fun _ => (profile_unit _).1)
    (fun _ => (profile_unit _).1)
  · rw [winding_mass]
    exact profiles_positive S (frequency_positive v.terminal)
  simp_rw [actual_test]
  exact stage_quotient L

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.anchor_value
#print axioms XuGap.MagneticGrid.spanning_away
#print axioms XuGap.MagneticGrid.winding_mass
#print axioms XuGap.MagneticGrid.winding_anchor
