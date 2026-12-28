import FineQuotient

/-!
# The ordered limit and the normalized chiral coefficient of the original magnetic measure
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

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l₀ : Filter α}
    {P : Separated I E} {Q : Separated J₀ F}
    {M : MovingProbes P l₀} {N : MovingProbes Q l₀}
    {R₀ : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ : ℂ}
theorem fixed_even (A : Boxes S) (i j : ℕ) : Even (A.fixed i j).side := by
  change Even (S.n * A.L^(A.N j))
  rw [A.side]
  exact (((by decide : Even 32).mul_right _).mul_right _).mul_right _

theorem stage_even (t : ℕ × ℕ) : Even (L.stage t).side := fixed_even A _ _

def pfVacuum (b : Micro S) := ∫ U, pfDensity b U ∂linkMeasure b.side

theorem stage_positive :
    ∀ᶠ t in inOrder, 0 < (pfVacuum (L.stage t)).re ∧ (pfVacuum (L.stage t)).im = 0 ∧
      0 < (normalizedMass (L.stage t) (unitProbe (3^p.j) 0) (unitProbe (3^p.j) π)).re := by
  filter_upwards [stages_available L] with t h
  rw [pfVacuum,(pf_integrable _ (stage_even L t)).2,normalized_probes _ (stage_even L t),
    Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_im,Micro.quotient]
  obtain ⟨u,y,_⟩ := compensated_margins h
  exact ⟨u,rfl,div_pos y u⟩

theorem stage_original :
    Tendsto (fun t => normalizedMass (L.stage t) (unitProbe (3^p.j) 0) (unitProbe (3^p.j) π))
      inOrder (𝓝 (L.value:ℂ)) := by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (stage_quotient L)).congr'
  exact Eventually.of_forall fun t => (normalized_probes _ (stage_even L t) _).symm

variable [l₀.NeBot] [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (D : BoxComparison R₀ M N m ξ L k)

include D in
theorem original_limits (cf : Continuous f) (cg : Continuous g)
    (pf : isPeriodic f) (pg : isPeriodic g) (sep : tsupport f ×ˢ tsupport g ⊆ offPeriods) :
    Tendsto (fun t => normalizedMass (L.stage t) f g) inOrder
      (𝓝 (ξ * (↑(profileMass S f * profileMass S g):ℂ))) := by
  have hp := profiles_positive S (frequency_positive v.terminal)
  have e : (↑(L.value / profiles S (3^p.j)):ℂ) = ξ := by
    rw [Complex.ofReal_div]
    exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hp.ne')).mpr (box_neutral L D).1
  have h := transferred_signed L D.motion D.centers sep cf cg pf pg
  rw [Complex.ofReal_mul,e] at h
  apply h.congr'
  exact Eventually.of_forall fun t => (normalized_mass _ (stage_even L t) _ _).symm

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.fixed_even
#print axioms XuGap.MagneticGrid.stage_even
#print axioms XuGap.MagneticGrid.stage_positive
#print axioms XuGap.MagneticGrid.stage_original
#print axioms XuGap.MagneticGrid.original_limits
