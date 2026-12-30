import WilsonPatch.ColorSource
import WilsonPatch.OrbitSector

/-!
# Orbit lower bounds on the original magnetic sea and its ordered pair
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



theorem orbit_vacuum (m : 0 < M)
    (g : (0+4*(M:ℝ)⁻¹*b.side)*(b.side:ℝ)⁻¹^2 ≤ 1/960)
    (t : flatLate (XuGap.MagneticGrid.meshCost 0 (M:ℝ)⁻¹ b.side) vacuumPath b.side) :
    orbitSector M b.side b.β 0 (emptyFloor b.side) ≤ b.vac.integral :=
  orbit_integral m _ (empty_floor_pos _).le b.vac 1 (flat_chart _) g
    (fun A h => color_empty h A) (fun _ h e => flat_ball (by positivity) e h t)

theorem orbit_pair (m : 0 < M)
    (g : (chartPrice p.s+4*(M:ℝ)⁻¹*b.side)*(b.side:ℝ)⁻¹^2 ≤ 1/960)
    (t : wideTime p.s (XuGap.MagneticGrid.meshCost (chartPrice p.s) (M:ℝ)⁻¹ b.side) b.side (3^p.j)) :
    orbitSector M b.side b.β (chartPrice p.s) (markedFloor p b.side b.mass) ≤
      (b.pair (3^p.j)).integral :=
  orbit_integral m _ (marked_floor_pos p _ (micro_mass b).2).le (b.pair (3^p.j))
    (reference p.s.ε b.side) (reference_chart p.s _) g
    (fun A h => color_double h A _ _) (fun _ h e => marked_ball p (by positivity) e h t b.mass)

#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_vacuum
#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_pair

end XuGap.MagneticGrid.WilsonPatch
