import XuGap.PhysicalResolution
import XuGap.RowEnergy

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Total variation for projected row pairings

Each squared height enters once. No cardinality factor, dimension
factor or minimum spectral spacing enters the bounds.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} {S : Finset ℝ}

theorem resolve_row (p : Resolves U S) (x : Test (Slot n)) :
    ∑ t ∈ S, x ᵥ* atom U t = x := by
  rw [← row_mul_sum,p.2,Matrix.vecMul_one]

theorem row_atom_pair (ha : gaugeDensity β U ≠ 0) (s : ℝ) (x y : Test (Slot n)) :
    rowMetric (x ᵥ* atom U s) (y ᵥ* atom U s) = rowMetric (x ᵥ* atom U s) y := by
  rw [row_transport,atom_adjoint ha,Matrix.vecMul_vecMul,(atom_fibre ha s).sq]

theorem resolve_metric (ha : gaugeDensity β U ≠ 0) (p : Resolves U S)
    (x y : Test (Slot n)) :
    ∑ s ∈ S, rowMetric (x ᵥ* atom U s) (y ᵥ* atom U s) = rowMetric x y := by
  simp only [row_atom_pair ha]
  rw [← row_sum_metric,resolve_row p]

theorem resolve_power (ha : gaugeDensity β U ≠ 0) (p : Resolves U S)
    (x : Test (Slot n)) :
    ∑ s ∈ S, rowPower (x ᵥ* atom U s) = rowPower x := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,rowPower_inner,resolve_metric ha p]

theorem spectral_bessel (ha : gaugeDensity β U ≠ 0) (T : Finset ℝ)
    (x : Test (Slot n)) :
    ∑ t ∈ T, rowPower (x ᵥ* atom U t) ≤ rowPower x := by
  obtain ⟨S,p⟩ := original_resolution ha
  calc
    _ ≤ ∑ t ∈ T ∪ S, rowPower (x ᵥ* atom U t) :=
      sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => rowPower_nn _
    _ = ∑ t ∈ S, rowPower (x ᵥ* atom U t) := by
      refine (sum_subset subset_union_right ?_).symm
      intro t _ ht
      rw [outside_resolution ha p ht,Matrix.vecMul_zero,rowPower_zero]
    _ = _ := resolve_power ha p x

theorem spectral_products (ha : gaugeDensity β U ≠ 0) (T : Finset ℝ)
    (x y : Test (Slot n)) :
    ∑ t ∈ T, rowLength (x ᵥ* atom U t) * rowLength (y ᵥ* atom U t) ≤
      rowLength x * rowLength y := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt T (fun t => rowLength (x ᵥ* atom U t))
    (fun t => rowLength (y ᵥ* atom U t))).trans ?_
  simp only [rowLength_sq]
  exact mul_le_mul (Real.sqrt_le_sqrt (spectral_bessel ha T x))
    (Real.sqrt_le_sqrt (spectral_bessel ha T y)) (Real.sqrt_nonneg _) (rowLength_nn _)

theorem spectral_variation (ha : gaugeDensity β U ≠ 0) (T : Finset ℝ)
    (x y : Test (Slot n)) :
    ∑ t ∈ T, ‖(x ᵥ* atom U t) ⬝ᵥ y‖ ≤ rowLength x * rowLength y := by
  have h := spectral_products ha T x (conjugated y)
  rw [rowLength_conj] at h
  refine le_trans (sum_le_sum ?_) h
  intro t _
  have d := row_inner_bound (x ᵥ* atom U t) (conjugated y ᵥ* atom U t)
  rwa [row_atom_pair ha,rowMetric,conjugated_twice] at d

#print axioms XuGap.OriginalMeasure.Occupied.resolve_row
#print axioms XuGap.OriginalMeasure.Occupied.row_atom_pair
#print axioms XuGap.OriginalMeasure.Occupied.resolve_metric
#print axioms XuGap.OriginalMeasure.Occupied.resolve_power
#print axioms XuGap.OriginalMeasure.Occupied.spectral_bessel
#print axioms XuGap.OriginalMeasure.Occupied.spectral_products
#print axioms XuGap.OriginalMeasure.Occupied.spectral_variation

end XuGap.OriginalMeasure.Occupied
