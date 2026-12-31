import MpwEnd

/-!
# Subpower columns are closed under addition, constants and nonnegative powers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace MeanScaling

open LevelReadings
open SectorMoments (Width labels)
variable {n m k j : ℕ} {r : ℕ → ℝ} {f g : ℕ → ℂ} {δ : ℝ}

theorem slow_zero (r : ℕ → ℝ) : Slow r (fun _ => 0) := by
  intro ε _
  simpa only [mul_zero] using (tendsto_const_nhds (x := (0:ℂ)) (f := (atTop : Filter ℕ)))

theorem slow_sum {ι : Type} (s : Finset ι) (u : ι → ℕ → ℂ)
    (h : ∀ i ∈ s, Slow r (u i)) : Slow r (fun q => ∑ i ∈ s, u i q) := by
  intro ε e
  simpa only [Finset.mul_sum,Finset.sum_const_zero] using
    (tendsto_finset_sum s (fun i hi => h i hi ε e))

theorem slow_mul (a : ℂ) (h : Slow r f) : Slow r (fun q => a * f q) := by
  intro ε e
  have t := (h ε e).const_mul a
  rw [mul_zero] at t
  exact t.congr fun _ => mul_left_comm _ _ _

theorem slow_power (p : ∀ q, 0 < r q) (h : Slow r f) (d : 0 ≤ δ) :
    Slow r (fun q => power (r q) δ * f q) := by
  intro ε e
  exact (h (ε+δ) (add_pos_of_pos_of_nonneg e d)).congr fun q => by
    rw [power_add (p q),mul_assoc]

theorem slow_drop (h : Slow r f) (l : ∀ q, g q = f q) : Slow r g := by
  rw [funext l]
  exact h

#print axioms MeanScaling.slow_zero
#print axioms MeanScaling.slow_sum
#print axioms MeanScaling.slow_mul
#print axioms MeanScaling.slow_power
#print axioms MeanScaling.slow_drop
end MeanScaling
