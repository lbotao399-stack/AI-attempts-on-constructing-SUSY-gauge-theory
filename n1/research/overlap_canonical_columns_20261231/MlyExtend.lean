import MlySplit
import MpwRules

/-!
# Recover every input and every output functional by two finite expansions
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
variable {γ : LevelReadings.Index} {T : ℕ → Components n}
variable {F : Retractions}

theorem slow_on_input (e : Entries F r T) (a : γ ∈ multi n) (b : k ≤ n - 2 * order γ)
    (i : Width k) (V : Label.dim n) :
    Slow r (fun q => power (r q) (-(degree γ k)) * coeff F k i (T q γ V)) := by
  let h := fun j q => power (r q) (-(degree γ k)) * coeff F k i (T q γ (labels n j))
  let c := fun j => (labels n).repr V j
  refine slow_drop (slow_sum Finset.univ (fun j q => c j * h j q)
    (fun j _ => slow_mul _ (e γ a k b i j))) ?_
  intro q
  let L := (coeff F k i).comp (((Label.dim (n - 2 * order γ)).subtype).comp (T q γ))
  have s := congrArg L ((labels n).sum_repr V)
  simp only [map_sum,map_smul,smul_eq_mul] at s
  change power _ _ * L V = _
  rw [← s,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem slow_on_slice (e : Entries F r T) (a : γ ∈ multi n) (b : k ≤ n - 2 * order γ)
    (V : Label.dim n) (l : Label →ₗ[ℂ] ℂ) :
    Slow r (fun q => power (r q) (-(degree γ k)) * l (slice F k (T q γ V))) := by
  let h := fun i q => power (r q) (-(degree γ k)) * coeff F k i (T q γ V)
  refine slow_drop (slow_sum Finset.univ (fun i q => l (labels k i) * h i q)
    (fun i _ => slow_mul _ (slow_on_input e a b i V))) ?_
  intro q
  rw [← coords,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul]
  dsimp only [h]
  ring

#print axioms MeanScaling.slow_on_input
#print axioms MeanScaling.slow_on_slice
end MeanScaling
