import ThermalWords.Cells
import TwistedVacuum.Rotate

/-! Multiplication of the Wilson spin and colour blocks. -/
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

omit [NeZero n] in
theorem block_product (M N : Op n) (x y : Site n) :
    siteBlock x y (M*N) = ∑ z, siteBlock x z M * siteBlock z y N := by
  ext i j
  simp only [siteBlock,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.mul_apply,
    Fintype.sum_prod_type]

omit [NeZero n] in
theorem block_unit (x y : Site n) :
    siteBlock x y 1 = if x = y then 1 else 0 := by
  ext i j
  by_cases h : x = y <;> simp [h,siteBlock,Matrix.one_apply]

def Relate (e : Equiv.Perm (Site n)) (f : Site n → FiberM) (M N : Op n) :=
  ∀ x y, siteBlock x y N = f x * siteBlock (e x) (e y) M * star (f y)

def Ortho (f : Site n → FiberM) : Prop :=
  ∀ x, star (f x) * f x = 1 ∧ f x * star (f x) = 1

#print axioms BoundaryWords.block_product
#print axioms BoundaryWords.block_unit
#print axioms BoundaryWords.Relate
#print axioms BoundaryWords.Ortho

end BoundaryWords
end
