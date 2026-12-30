import WilsonPatch.ColorGauge
import WilsonPatch.FrameBound
import WideThreshold

/-!
# The gauge orbit of a full ball in the original unintegrated column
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



def orbitVolume (M n : ℕ) := linkPrice (8*M*n) ^ (3*n^4+1)

theorem orbit_volume_pos (M n : ℕ) : 0 < orbitVolume M n :=
  pow_pos (link_price_pos _) _

theorem price_radius (m : 0 < M) (n : ℕ) [NeZero n] :
    8 / (↑(8*M*n:ℕ):ℝ) = (M:ℝ)⁻¹/n := by
  have u := NeZero.pos n
  push_cast
  field_simp
  ring

def orbitSector (M n : ℕ) (β C v : ℝ) :=
  orbitVolume M n * (gaugeFloor n β (C+4*(M:ℝ)⁻¹*n) * v)

theorem orbit_integral (m : 0 < M) (v : ℝ) (a : 0 ≤ v) (y : Column b)
    (V : Config b.side) (u : chartSide V D)
    (g : (D+4*(M:ℝ)⁻¹*b.side)*(b.side:ℝ)⁻¹^2 ≤ 1/960)
    (e : ∀ (A : Config b.side) (h : Sites b.side),
      y.test (changeFrame (transitions b.side) h A) = y.test A)
    (z : ∀ A ∈ patch V ((M:ℝ)⁻¹/b.side), twistedGauge b.β A ≠ 0 → v ≤ y.test A) :
    orbitSector M b.side b.β D v ≤ y.integral := by
  have l := gaugeFloor_pos b.side b.β (D+4*(M:ℝ)⁻¹*b.side)
  have s := micro_side b
  rw [orbitSector,mul_comm,orbitVolume]
  apply orbit_mass (transitions b.side) V (density_integrable y)
    (density_nonneg y) (mul_nonneg l.le a) _ (by positivity)
  intro A h t
  rw [price_radius m] at t
  have q := gauge_margin b.nonneg g (expanded_chart u t)
  have j := l.trans_le q
  rw [Column.density,←gauge_color b.β h A,←e A h]
  exact mul_le_mul q (z _ t j.ne') a j.le

#print axioms XuGap.MagneticGrid.WilsonPatch.orbitVolume
#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_volume_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.price_radius
#print axioms XuGap.MagneticGrid.WilsonPatch.orbitSector
#print axioms XuGap.MagneticGrid.WilsonPatch.orbit_integral

end XuGap.MagneticGrid.WilsonPatch
