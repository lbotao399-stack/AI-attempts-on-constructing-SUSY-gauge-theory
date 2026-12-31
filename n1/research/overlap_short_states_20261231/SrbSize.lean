import SrbClaim
import SrpRatio
import MpwEnd

/-!
# Spend half the exponent allowance to absorb the schedule loss
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}
open LevelReadings LocalVacuumTests VacuumTestsFree SmoothProfiles
open SectorMoments (Width)
variable {n m : ℕ} {F : Retractions} {D : ℕ → Table n} {w : Window}
variable {S : Schwinger} {o : Ops} {R : Reference} {J : Label.dim n →ₗ[ℂ] Label}

theorem scaled (s : Schedule x r) (a : ℝ) (p : 0 < δ) (u : ℕ → ℂ)
    (v : Loss x (fun q => ‖u q‖) (fun q => r q ^ (a - δ/2))) :
    Tendsto (fun q => power (r q) (δ - a) * u q) atTop (𝓝 0) := by
  obtain ⟨B,C,t⟩ := v
  have l := (damp s C (half_pos p)).const_mul B
  rw [mul_zero] at l
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [t] with q b
  rw [norm_mul,power_norm (s.pos q)]
  refine (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg (s.pos q).le (δ-a))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add (s.pos q),show δ - a + (a - δ / 2) = δ / 2 by ring,
    mul_assoc]

theorem size : SizeClaim := by
  intro x r s n F D h γ k l i j t
  exact scaled s _ (show 0 < 1 / ((t:ℝ)+1) by positivity) _
    (h γ k l i j _ (by positivity))

#print axioms ShortSchedule.scaled
#print axioms ShortSchedule.size
end ShortSchedule
