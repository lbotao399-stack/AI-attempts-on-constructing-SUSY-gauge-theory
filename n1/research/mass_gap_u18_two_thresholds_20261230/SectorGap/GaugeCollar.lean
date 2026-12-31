import SectorGap.ExpGauge

/-!
# The actual support of the magnetic action

The action is evaluated on the magnetic lift, with one copy of each
base plaquette. Only the nonzero part of the original density matters
for either the signed insertion or the neutral word.
-/

noncomputable section
open MeasureTheory LatticeGap LatticeGap.Xi LatticeDag
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix.L2OpNorm

namespace SectorGap.Gauge
variable {n : ℕ} [NeZero n]

/-- A factor with zero collar kills the whole gauge density. -/
theorem loop_floor {U : Config n} {β : ℝ} (h : Magnetic.gaugeDensity β U ≠ 0)
    (x : Site n) {μ ν : Fin 4} (hμν : μ < ν) :
    1 - 1 / 28800 < loopTrace U x μ ν := by
  have k := Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp h x (Finset.mem_univ x)) μ
      (Finset.mem_univ μ)) ν (Finset.mem_univ ν)
  rw [if_pos hμν, plaquetteWeight, ← plaquette_group_matrix] at k
  have b := collar_chord_lt _ (right_ne_zero_of_mul k)
  have d := mul_self_lt_mul_self (norm_nonneg _) b
  rw [← sq, fundamental_chord_sq] at d
  rw [loopTrace, ← plaquette_group_matrix]
  linarith only [d]

def radius (n : ℕ) : ℝ := 6 * (n:ℝ)^4 / 57600
def center (n : ℕ) : ℝ := 6 * (n:ℝ)^4 - radius n

theorem narrow {U : Config n} {β : ℝ} (h : Magnetic.gaugeDensity β U ≠ 0) :
    |action U - center n| ≤ radius n := by
  have floor : (1 - 1 / 28800) * (6 * (n:ℝ)^4) ≤ action U := by
    calc
      _ = ∑ _x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
          if μ < ν then (1 - 1/28800 : ℝ) else 0 := by
        simp only [planes]
        norm_num [Site]
        <;> ring
      _ ≤ _ := by
        unfold action
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
          Finset.sum_le_sum fun ν _ => ?_
        split
        · next p => exact (loop_floor h x p).le
        · exact le_rfl
  have hi := (abs_le.mp (action_bound U)).2
  rw [abs_le,center,radius]
  constructor <;> linarith

/-- The truncation to the short interval only affects zero-weight
links. It makes the continuous action bound valid everywhere. -/
def clipped (U : Config n) : ℝ :=
  max (-radius n) (min (radius n) (action U - center n))

theorem clipped_cont : Continuous (clipped (n := n)) :=
  continuous_const.max (continuous_const.min (action_cont.sub continuous_const))

theorem clipped_bound (U : Config n) : |clipped U| ≤ radius n := by
  have p : 0 ≤ radius n := by unfold radius; positivity
  rw [abs_le,clipped]
  exact ⟨le_max_left _ _, max_le (neg_le_self p) (min_le_left _ _)⟩

theorem clipped_eq {U : Config n} (h : Magnetic.gaugeDensity 0 U ≠ 0) :
    clipped U = action U - center n := by
  obtain ⟨l,r⟩ := abs_le.mp (narrow h)
  rw [clipped, min_eq_right r, max_eq_right l]

def short (n : ℕ) [NeZero n] (β : ℝ) : ExpCut.Tilt (Config n) :=
  ⟨clipped, radius n, β, clipped_cont, clipped_bound⟩

theorem restore (O : Config n → Obs n) (β : ℝ) :
    Real.exp (β * center n) * (short n β).actual (linkMeasure n) (base O) =
      (tilt n β).actual (linkMeasure n) (base O) := by
  unfold ExpCut.Tilt.actual
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change Real.exp (β * center n) * (Real.exp (β * clipped U) * base O U) =
    Real.exp (β * action U) * base O U
  by_cases h : Magnetic.gaugeDensity 0 U = 0
  · simp [base,h]
  rw [clipped_eq h, ← mul_assoc, ← Real.exp_add,
    show β * center n + β * (action U - center n) = β * action U by ring]

theorem neutral_zero (g : Geometry) :
    0 < ∫ U, neutral g.n U ∂linkMeasure g.n := by
  have p := PhysicalSector.magnetic_positive g 0
  rw [← normalizer] at p
  simpa only [ExpCut.Tilt.actual, tilt, zero_mul, Real.exp_zero, one_mul] using p

end SectorGap.Gauge

#print axioms SectorGap.Gauge.loop_floor
#print axioms SectorGap.Gauge.narrow
#print axioms SectorGap.Gauge.clipped_cont
#print axioms SectorGap.Gauge.clipped_bound
#print axioms SectorGap.Gauge.clipped_eq
#print axioms SectorGap.Gauge.restore
#print axioms SectorGap.Gauge.neutral_zero
