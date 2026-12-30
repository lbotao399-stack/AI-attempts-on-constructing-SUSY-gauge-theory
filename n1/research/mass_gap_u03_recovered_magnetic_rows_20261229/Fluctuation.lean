import Recovered.Gates
import PairCriterion

/-! The first physical coordinate gives a quantitative variance witness. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W} {b₀ : Terms s.scale}
variable {F : Boxes S} {I : ℕ → ℕ} {z₀ : SectorLimits F I}

theorem coordinate_mean (p : PatchChoice) (z₀ : SectorLimits F I) :
    2 * (∫ x, sightTest p x ∂z₀.law) ≤ 4 * wave p^2 *
      ((∫ x, differenceSq (circleMode 0 true) x ∂z₀.law) +
       (∫ x, differenceSq (circleMode 0 false) x ∂z₀.law)) := by
  have a : sightTest p + flipPair (sightTest p) ≤ (4*wave p^2) •
      (differenceSq (circleMode 0 true) + differenceSq (circleMode 0 false)) :=
    fun x => coordinate_bound p x
  have h := z₀.outer.1.2.1.1 _ (sub_nonneg.mpr a)
  rw [map_sub,map_smul,map_add,map_add,smul_eq_mul,z₀.outer.1.2.1.2.1] at h
  simp only [SectorLimits.law,pair_representation]
  linarith only [h]

def separation (v : Terms t) := (v.price / v.cap) / (4*wave p^2)

theorem separation_pos (v : Terms t) : 0 < separation v :=
  div_pos (div_pos v.price_pos v.cap_pos) (by have := wave_pos p; positivity)

theorem fixed_coordinate (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    ∃ m : Bool, separation v ≤ ∫ x, differenceSq (circleMode 0 m) x ∂z₀.law := by
  have u := (mul_le_mul_of_nonneg_left (probe_fraction s h)
    (by norm_num : (0:ℝ) ≤ 2)).trans (coordinate_mean p z₀)
  have w : 0 < 4*wave p^2 := by have := wave_pos p; positivity
  by_cases q : v.price/v.cap ≤ 4*wave p^2 *
      (∫ x, differenceSq (circleMode 0 true) x ∂z₀.law)
  · exact ⟨true, (div_le_iff₀' w).mpr q⟩
  exact ⟨false,(div_le_iff₀' w).mpr (by linarith only [u,q])⟩

theorem fixed_variance (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    ∃ m : Bool, separation v ≤ (∫ x, differenceSq (circleMode 0 m) x ∂z₀.law) ∧
      ∀ᶠ u in inOrder, separation v / 8 ≤ meanVariance (z₀.stage u) (circleMode 0 m) := by
  obtain ⟨m,b⟩ := fixed_coordinate s h
  refine ⟨m,b,?_⟩
  have e := (half_lt_self (separation_pos v)).trans_le b
  have a := sector_limit_test z₀ (differenceSq (circleMode 0 m))
  filter_upwards [a.eventually (lt_mem_nhds e)] with u g
  have b' := lt_of_lt_of_le g (mean_spread_bounds (z₀.stage u) (circleMode 0 m)).2
  linarith only [b']

#print axioms XuGap.MagneticGrid.Recovered.coordinate_mean
#print axioms XuGap.MagneticGrid.Recovered.separation
#print axioms XuGap.MagneticGrid.Recovered.separation_pos
#print axioms XuGap.MagneticGrid.Recovered.fixed_coordinate
#print axioms XuGap.MagneticGrid.Recovered.fixed_variance

end XuGap.MagneticGrid.Recovered
end
