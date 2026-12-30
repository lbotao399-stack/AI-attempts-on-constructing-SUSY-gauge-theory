import Recovered.Clearance

/-! Sufficient Ward input on fixed separated paths, with no joint mesh and regulator rate. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {S : MagneticScales} {L : Micro S} {F : Boxes S} {I : ℕ → ℕ}
variable {f g : MagCoord → ℝ} {h w : C(PairBox,ℝ)} {k l : ℕ}
variable {R : ℕ → ℝ} {z₀ : SectorLimits F I}
variable {P : ∀ k, 0 < R k} (Z : ShellSelection P z₀)
open Metric
open scoped Classical
variable {D : Filter (ℕ × ℕ)} {x y z : MagCoord × MagCoord}
variable {m : ℕ} {p : PatchChoice}

open XuGap.MagneticFock947
open scoped ContDiff
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {u : ℝ}


def defect (L : Micro S) (m : ℕ) (x y : MagCoord × MagCoord) :=
  ∫ r in (0:ℝ)..1, ‖slope L m x y r‖

theorem shift_bound (h : Even L.side) (m : ℕ) (x y : MagCoord × MagCoord) :
    ‖centerRead L m y - centerRead L m x‖ ≤ defect L m x y := by
  rw [←integrated_path h]
  exact intervalIntegral.norm_integral_le_integral_norm zero_le_one

theorem shift_from_defect
    (h : Tendsto (fun t => defect (z₀.stage t) m x y) D (𝓝 0)) :
    aligned z₀ D m y x :=
  squeeze_zero_norm (fun t => shift_bound (L:=z₀.stage t) (fixed_even _ _ _) m x y) h

def directed (z₀ : SectorLimits F I) (D : Filter (ℕ × ℕ)) :=
  ∀ x ∈ offPeriods, ∃ U ∈ 𝓝 x, ∀ᶠ m in atTop, ∀ y ∈ U, clearPath m x y →
    Tendsto (fun t => defect (z₀.stage t) m x y) D (𝓝 0)

theorem directed.moves (h : directed z₀ D) : translations z₀ D := by
  intro x e
  obtain ⟨U,a,b⟩ := h x e
  obtain ⟨V,c,d⟩ := cleared e
  refine ⟨U ∩ V,inter_mem a c,?_⟩
  filter_upwards [b,d] with m p q
  exact fun y s => shift_from_defect (p y s.1 (q y s.2))

theorem directions_are_source_terms (h : Even L.side) (m : ℕ) (x y : MagCoord × MagCoord)
    (r : ℝ) : slope L m x y r =
      (normalizedMass L (velocity m x.1 y.1 r) (slide m x.2 y.2 r) +
      normalizedMass L (slide m x.1 y.1 r) (velocity m x.2 y.2 r)).re := by
  rw [normalized_mass L h,normalized_mass L h,Complex.add_re]
  rfl

#print axioms XuGap.MagneticGrid.Recovered.defect
#print axioms XuGap.MagneticGrid.Recovered.shift_bound
#print axioms XuGap.MagneticGrid.Recovered.shift_from_defect
#print axioms XuGap.MagneticGrid.Recovered.directed
#print axioms XuGap.MagneticGrid.Recovered.directed.moves
#print axioms XuGap.MagneticGrid.Recovered.directions_are_source_terms

end XuGap.MagneticGrid.Recovered
end
