import MlyExtend

/-!
# Construct the level decomposition and its uniform scalar estimates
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

def parts (F : Retractions) (r : ℕ → ℝ) (T : ℕ → Components n)
    (q : ℕ) (γ : LevelReadings.Index) (k : ℕ) : Label.dim n →ₗ[ℂ] Label :=
  if γ ∈ multi n ∧ k ≤ n - 2 * order γ then
    power (r q) (-(degree γ k)) •
      (slice F k).comp ((Label.dim (n - 2 * order γ)).subtype.comp (T q γ))
  else 0

theorem part_val (a : γ ∈ multi n) (b : k ≤ n - 2 * order γ)
    (F : Retractions) (r : ℕ → ℝ) (T : ℕ → Components n) (q : ℕ) (V : Label.dim n) :
    parts F r T q γ k V = power (r q) (-(degree γ k)) • slice F k (T q γ V) := by
  rw [parts,if_pos ⟨a,b⟩]
  rfl

theorem of_entries (p : ∀ q, 0 < r q) (h : Tendsto r atTop (𝓝 0))
    (e : Entries F r T) : CanonicalSizeLevel r T := by
  refine ⟨parts F r T,?_,?_,?_⟩
  · intro q γ k V
    by_cases z : γ ∈ multi n ∧ k ≤ n - 2 * order γ
    · rw [part_val z.1 z.2]
      exact (Label.dim k).smul_mem _ (slice_mem F k _)
    · rw [parts,if_neg z]
      exact (Label.dim k).zero_mem
  · intro q γ a V
    refine (reconstruct F (T q γ V).property).symm.trans ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have b := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    change _ = power (r q) (degree γ k) • parts F r T q γ k V
    rw [part_val a b,smul_smul,← power_add (p q),add_neg_cancel]
    simp [power]
  intro ε he γ k V l
  have slow : Slow r (fun q => l (parts F r T q γ k V)) := by
    by_cases z : γ ∈ multi n ∧ k ≤ n - 2 * order γ
    · refine slow_drop (slow_on_slice e z.1 z.2 V l) (fun q => ?_)
      rw [part_val z.1 z.2,map_smul,smul_eq_mul]
    · refine slow_drop (slow_zero r) (fun q => ?_)
      simp [parts,z]
  exact (slow_iff p h _).mp slow ε he

#print axioms MeanScaling.parts
#print axioms MeanScaling.part_val
#print axioms MeanScaling.of_entries
end MeanScaling
