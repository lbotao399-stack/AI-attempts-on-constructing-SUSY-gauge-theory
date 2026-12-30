import WilsonPatch.Regime
import WilsonPatch.ColumnPrice

/-!
# Finite lower bounds on the original Haar integrals with the physical mass normalization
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
variable (r : Reference) (b : Micro S)

def vacuumFloor (r : Reference) (b : Micro S) :=
  volume b.side * (relative r.c b.β 4 * flatVolume b.side)

def pairFloor (r : Reference) (b : Micro S) :=
  volume b.side * (relative r.c b.β r.D * signal r.p b.mass b.side)

theorem vacuum_floor_pos : 0 < vacuumFloor r b :=
  mul_pos (volume_pos _) (mul_pos (Real.exp_pos _) (flat_volume_pos _))

theorem pair_floor_pos : 0 < pairFloor r b :=
  mul_pos (volume_pos _) (mul_pos (Real.exp_pos _) (signal_pos r.p (micro_mass b).2 _))

theorem vacuum_min (a : Ready r b.side) :
    baseline b.β b.side * vacuumFloor r b ≤ b.vac.integral := by
  let w := baseFloor r.c b.β 4 b.side * flatVolume b.side
  have t (U) (q : U ∈ patch (1:Config b.side) ((b.side:ℝ)⁻¹^4)) : w ≤ b.vac.density U := by
    have h := inside_flat q
    obtain ⟨v,g⟩ := gauge_on_flat r b.nonneg a h
    exact mul_le_mul v (empty_point g a.flat h).1 (flat_volume_pos _).le (gauge_positive _ _)
  have p : 0 < w := mul_pos (floor_pos _ _ _ _) (flat_volume_pos _)
  have e : baseline b.β b.side * vacuumFloor r b = volume b.side * w := by
    unfold w baseFloor vacuumFloor
    ring
  rw [e]
  exact (mul_le_mul_of_nonneg_right (volume_le _) p.le).trans
    (patch_integral 1 _ w _ (density_integrable b.vac) (density_nonneg _) t)

theorem pair_min (a : Ready r b.side) :
    baseline b.β b.side * pairFloor r b ≤ (b.pair (3^r.p.j)).integral := by
  let w := baseFloor r.c b.β r.D b.side * signal r.p b.mass b.side
  have t (U) (q : U ∈ pool r b.side) : w ≤ (b.pair (3^r.p.j)).density U := by
    obtain ⟨v,g⟩ := gauge_on_pool r b.nonneg a q
    exact mul_le_mul v ((marked_point a.even g a.start q).2.1 b.mass)
      (signal_pos r.p (micro_mass b).2 _).le (gauge_positive _ _)
  have p : 0 < w := mul_pos (floor_pos _ _ _ _) (signal_pos r.p (micro_mass b).2 _)
  have e : baseline b.β b.side * pairFloor r b = volume b.side * w := by
    unfold w baseFloor pairFloor
    ring
  rw [e]
  exact (mul_le_mul_of_nonneg_right (volume_le (reference r.p.s.ε b.side)) p.le).trans
    (patch_integral _ _ w _ (density_integrable (b.pair (3^r.p.j))) (density_nonneg _) t)

theorem vacuum_positive (a : Ready r b.side) : 0 < b.vac.integral :=
  (mul_pos (baseline_pos _ _) (vacuum_floor_pos r b)).trans_le (vacuum_min r b a)

theorem pair_positive (a : Ready r b.side) : 0 < (b.pair (3^r.p.j)).integral :=
  (mul_pos (baseline_pos _ _) (pair_floor_pos r b)).trans_le (pair_min r b a)

def quotientFloor (r : Reference) (b : Micro S) :=
  pairFloor r b / polarGain b.β b.side

def quotientCeiling (r : Reference) (b : Micro S) :=
  polarGain b.β b.side * (b.pair (3^r.p.j)).scale / vacuumFloor r b

theorem quotient_floor_pos : 0 < quotientFloor r b :=
  div_pos (pair_floor_pos r b) (polar_pos _ _)

theorem quotient_bounds (a : Ready r b.side) :
    quotientFloor r b ≤ b.quotient (3^r.p.j) ∧
      b.quotient (3^r.p.j) ≤ quotientCeiling r b := by
  have g : b.vac.integral ≤ baseline b.β b.side * polarGain b.β b.side := by
    simpa [Micro.vac] using integral_upper b r.c b.vac
  exact quotient_interval (polar_pos _ _) (baseline_pos _ _) (vacuum_floor_pos r b)
    (pair_floor_pos r b) _ (vacuum_min r b a) g (pair_min r b a)
      (integral_upper b r.c (b.pair (3^r.p.j)))

#print axioms XuGap.MagneticGrid.WilsonPatch.vacuumFloor
#print axioms XuGap.MagneticGrid.WilsonPatch.pairFloor
#print axioms XuGap.MagneticGrid.WilsonPatch.vacuum_floor_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_floor_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.vacuum_min
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_min
#print axioms XuGap.MagneticGrid.WilsonPatch.vacuum_positive
#print axioms XuGap.MagneticGrid.WilsonPatch.pair_positive
#print axioms XuGap.MagneticGrid.WilsonPatch.quotientFloor
#print axioms XuGap.MagneticGrid.WilsonPatch.quotientCeiling
#print axioms XuGap.MagneticGrid.WilsonPatch.quotient_floor_pos
#print axioms XuGap.MagneticGrid.WilsonPatch.quotient_bounds

end XuGap.MagneticGrid.WilsonPatch
