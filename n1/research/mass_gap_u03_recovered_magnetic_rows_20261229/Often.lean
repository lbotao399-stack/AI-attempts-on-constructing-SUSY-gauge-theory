import Recovered.Local
import PairCriterion

/-! A cofinal set of successful stages on the selected pair law suffices. -/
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
def tested (v : Terms t) (J : SectorLimits F I) :=
  ∃ᶠ u in inOrder, Nonempty (TestAt v (J.stage u))

theorem both_often (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    ∃ᶠ u in inOrder, v.price ≤
      (normalizedMass (z₀.stage u) (unitProbe (3^p.j) 0) (unitProbe (3^p.j) Real.pi)).re ∧
      (normalizedMass (z₀.stage u) 1 1).re ≤ v.cap := by
  apply (h.and_eventually (sector_admitted z₀)).mono
  rintro u ⟨⟨c⟩,g⟩
  rw [normalized_probes _ g.2.2.2.2,Complex.ofReal_re,total_mass _ g.2.2.2.2]
  exact relative_columns (s:=s) c g.1

theorem vacuum_survives (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) : z₀.out.1 < 1 := by
  refine lt_of_le_of_ne z₀.outer.1.1.2 fun a => ?_
  have b := (total_diverges z₀ a).eventually (eventually_gt_atTop v.cap)
  obtain ⟨_,⟨_,i⟩,j⟩ := ((both_often s h).and_eventually b).exists
  exact (not_lt_of_ge i) j

theorem total_limit_cap (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (h : tested v z₀) :
    z₀.out.1 / (1-z₀.out.1) ≤ v.cap :=
  le_of_tendsto_of_frequently (total_limit z₀ (vacuum_survives s h))
    ((both_often s h).mono fun _ j => j.2)

#print axioms XuGap.MagneticGrid.Recovered.tested
#print axioms XuGap.MagneticGrid.Recovered.both_often
#print axioms XuGap.MagneticGrid.Recovered.vacuum_survives
#print axioms XuGap.MagneticGrid.Recovered.total_limit_cap

end XuGap.MagneticGrid.Recovered
end
