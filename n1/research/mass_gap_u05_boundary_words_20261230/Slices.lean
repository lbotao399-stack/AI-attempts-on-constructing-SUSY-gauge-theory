import BoundaryWords.Margins

/-! Counting a coordinate layer by the three remaining coordinates. Indices beyond the period give zero. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}

def layer (a : Fin 4) (s : ℕ) (x : Site n) : ℝ :=
  if (coord x a).val = s then 1 else 0

omit [NeZero n] in
theorem layer_nonneg (a : Fin 4) (j : ℕ) (x : Site n) : 0 ≤ layer a j x := by
  unfold layer
  split <;> norm_num

omit [NeZero n] in
theorem slice_sum (a : Fin 4) (f : Fin n → ℝ) :
    ∑ x : Site n, f (coord x a) = (n:ℝ)^3 * ∑ i, f i := by
  unfold Site
  simp only [Fintype.sum_prod_type]
  fin_cases a <;> simp [coord,← Finset.mul_sum] <;> ring

omit [NeZero n] in
theorem layer_size (a : Fin 4) (j : ℕ) :
    ∑ x : Site n, layer a j x ≤ (n:ℝ)^3 := by
  by_cases hj : j < n
  · let t : Fin n := ⟨j,hj⟩
    have e (x : Site n) : (coord x a).val = j ↔ coord x a = t :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp only [layer,e]
    rw [slice_sum a (fun j => if j = t then 1 else 0)]
    simp
  · have e (x : Site n) : (coord x a).val ≠ j := by have := (coord x a).isLt; omega
    simp only [layer,if_neg (e _),Finset.sum_const_zero]
    positivity

def band (a : Fin 4) (s k : ℕ) (x : Site n) := ∑ j ∈ Finset.range (k+1), layer a (s+j) x

omit [NeZero n] in
theorem band_nonneg (a : Fin 4) (s k : ℕ) (x : Site n) : 0 ≤ band a s k x :=
  Finset.sum_nonneg fun _ _ => layer_nonneg _ _ _

#print axioms BoundaryWords.layer
#print axioms BoundaryWords.layer_nonneg
#print axioms BoundaryWords.slice_sum
#print axioms BoundaryWords.layer_size
#print axioms BoundaryWords.band
#print axioms BoundaryWords.band_nonneg

end BoundaryWords
end
