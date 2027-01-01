import BoundaryWords.Blocks

/-! Closure of a local unitary change of frame under the matrix operations. -/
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
variable {e : Equiv.Perm (Site n)} {f : Site n → FiberM} {M N P' Q' : Op n}

omit [NeZero n] in
theorem Relate.one (u : Ortho f) : Relate e f 1 1 := by
  intro x y
  by_cases h : x = y
  · subst y
    simp [block_unit,(u x).2]
  · simp [block_unit,h]

omit [NeZero n] in
theorem Relate.scale (h : Relate e f M N) (c : ℂ) : Relate e f (c • M) (c • N) := by
  intro x y
  rw [map_smul,map_smul,h,mul_smul_comm,smul_mul_assoc]

omit [NeZero n] in
theorem Relate.sub (h : Relate e f M N) (g : Relate e f P' Q') :
    Relate e f (M-P') (N-Q') := by
  intro x y
  rw [map_sub,map_sub,h,g,mul_sub,sub_mul]

omit [NeZero n] in
theorem Relate.mul (h : Relate e f M N) (g : Relate e f P' Q') (u : Ortho f) :
    Relate e f (M*P') (N*Q') := by
  intro x y
  rw [block_product,block_product,← Equiv.sum_comp e
    (fun z => siteBlock (e x) z M * siteBlock z (e y) P'),Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [h,g,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (star (f z)),(u z).1,
    mul_one,Matrix.mul_assoc (f x)]

#print axioms BoundaryWords.Relate.one
#print axioms BoundaryWords.Relate.scale
#print axioms BoundaryWords.Relate.sub
#print axioms BoundaryWords.Relate.mul

end BoundaryWords
end
