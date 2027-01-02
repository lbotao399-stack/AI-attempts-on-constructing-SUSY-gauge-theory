import ExactContacts.GridPositive
import ExactContacts.MagneticTransfer

/-!
# A uniform bound for the full undivided table, with the actual magnetic gauge mass
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}
variable {n : ℕ} [NeZero n]

def gaugeIntegral (n : ℕ) [NeZero n] (β : ℝ) :=
  ∫ U, Magnetic.gaugeDensity β U ∂linkMeasure n

def exactGrid (β : ℝ) (x y : Point n) :=
  ∫ U, linkEntry β x y U ∂linkMeasure n

theorem gauge_nonneg (n : ℕ) [NeZero n] (β : ℝ) : 0 ≤ gaugeIntegral n β :=
  integral_nonneg (Recon.Flux.density_nonneg _)

theorem entry_price (b : Geometry) (β : ℝ) (x y : Point b.n) :
    |exactGrid β x y| ≤ gaugeIntegral b.n β := by
  rw [←Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (Radial.magnetic_finite b.n β)
  refine .of_forall fun U => ?_
  rw [←entry_zero b β x y U,Real.norm_eq_abs,abs_of_nonneg (massiveEntry_nonneg b _ _ _ _ _)]
  by_cases h : XuGap.MagneticGrid.twistedGauge β U = 0
  · rw [←gauge_eq]
    simp [h,massiveEntry]
  rw [massiveEntry,deformed_zero]
  split
  · exact Recon.Flux.density_nonneg _ _
  rw [←gauge_eq]
  exact mul_le_of_le_one_right (XuGap.MagneticGrid.gauge_positive _ _)
    (Radial.switch_unit _ h).2

theorem native_grid (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i) (N : ℕ) :
    numerator X i N (f,g) = (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) *
      readout X N f g (exactGrid (P.tr.β i N)) := by
  rw [sample_numerator s b (Nat.lt_succ_self _)]
  simp only [funext (fun x => funext (entry_table (X.lattice N) (Nat.lt_succ_self _)
    (P.tr.β i N) x))]
  rfl

end ExactContacts.Sampling
