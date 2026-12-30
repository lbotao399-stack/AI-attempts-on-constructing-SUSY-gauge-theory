import Recovered.Often
import PairWitness
import MeshAnchor

/-! The original separated reading, its explicit limiting margin and every continuous pair test. -/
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
def sightTest (p : PatchChoice) :=
  pairedTest (unit_continuous (3^p.j) 0) (unit_continuous (3^p.j) Real.pi)

def observed (p : PatchChoice) (z : SectorLimits F I) :=
  z.out.1 * (∫ x, sightTest p x ∂z.law) / (1-z.out.1)

theorem profile_limit (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    Tendsto (fun u => normalizedMass (z₀.stage u) (unitProbe (3^p.j) 0)
      (unitProbe (3^p.j) Real.pi)) inOrder (𝓝 (observed p z₀:ℂ)) :=
  all_pair_limits z₀ (vacuum_survives s h) (unit_continuous _ _) (unit_continuous _ _)

theorem limit_price (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) : v.price ≤ observed p z₀ := by
  have b := (Complex.continuous_re.tendsto _).comp (profile_limit s h)
  exact ge_of_tendsto_of_frequently b ((both_often s h).mono fun _ z => z.1)

theorem measured_spread (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    0 < z₀.out.1 ∧ 0 < z₀.law distinctSites := by
  exact positive_requires z₀ (vacuum_survives s h) (unit_continuous _ _) (unit_continuous _ _)
    (fun _ => (profile_unit _).1) (fun _ => (profile_unit _).1) (spanning_away _)
    ⟨_,v.price_pos.trans_le (limit_price s h),profile_limit s h⟩

theorem probe_fraction (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    v.price / v.cap ≤ ∫ x, sightTest p x ∂z₀.law := by
  have a := vacuum_survives s h
  have r := limit_price s h
  unfold observed at r
  rw [mul_div_right_comm] at r
  have e : 0 < (∫ x, sightTest p x ∂z₀.law) :=
    pos_of_mul_pos_right (v.price_pos.trans_le r)
      (div_nonneg z₀.outer.1.1.1 (sub_pos.mpr a).le)
  exact (div_le_iff₀' v.cap_pos).mpr (r.trans
    (mul_le_mul_of_nonneg_right (total_limit_cap s h) e.le))

#print axioms XuGap.MagneticGrid.Recovered.sightTest
#print axioms XuGap.MagneticGrid.Recovered.observed
#print axioms XuGap.MagneticGrid.Recovered.profile_limit
#print axioms XuGap.MagneticGrid.Recovered.limit_price
#print axioms XuGap.MagneticGrid.Recovered.measured_spread
#print axioms XuGap.MagneticGrid.Recovered.probe_fraction

end XuGap.MagneticGrid.Recovered
end
