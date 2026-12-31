import BoundaryWords.Harmonics
import TwistedVacuum.SpinChange

/-! The modes are invariant under arbitrary local SU(2) frame changes. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 130000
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

def colorField (g : Site n → SU2) (x : Site n) := fiberColor (adMatrix (g x))

omit [NeZero n] in
theorem color_ortho (g : Site n → SU2) : Ortho (colorField g) := by
  intro x
  simp only [colorField,fiberColor_star,fiberColor_mul,adjoint_unitaryL,adjoint_unitaryR,
    fiberColor_one,and_self]

omit [NeZero n] in
theorem color_block (g : Site n → SU2) (x y : Site n) :
    siteBlock x y (gaugeFrame g) = if y = x then colorField g x else 0 := by
  ext i j
  by_cases e : y = x <;> simp [siteBlock,gaugeFrame,blockShift,e,colorField]

omit [NeZero n] in
theorem color_star (g : Site n → SU2) (x y : Site n) :
    siteBlock x y (star (gaugeFrame g)) = if x = y then star (colorField g y) else 0 := by
  change star (siteBlock y x (gaugeFrame g)) = _
  rw [color_block,apply_ite star,star_zero]

theorem gauge_wilson (g : Site n → SU2) (U : Config n) :
    Relate (Equiv.refl _) (colorField g) (wilsonH U) (wilsonH (gauge ∅ g U)) := by
  intro x y
  rw [← mixed_A (gauge _ _ _),mixed_gauge,mixed_A,frame_real]
  rw [block_product]
  simp only [color_star,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Equiv.refl_apply]
  rw [block_product]
  simp [color_block,ite_mul]

theorem gauge_cell (g : Site n → SU2) (k : ℕ) (x : Site n) (U : Config n) :
    modeCell k x (gauge ∅ g U) = modeCell k x U := by
  have b := gauge_wilson g U
  have s : Relate (Equiv.refl _) (colorField g) (wilsonH U ^ 2) (wilsonH (gauge ∅ g U) ^ 2) := by
    rw [pow_two,pow_two]
    exact b.mul b (color_ortho g)
  exact trace_invariance (color_ortho g) s k x

#print axioms BoundaryWords.colorField
#print axioms BoundaryWords.color_ortho
#print axioms BoundaryWords.color_block
#print axioms BoundaryWords.color_star
#print axioms BoundaryWords.gauge_wilson
#print axioms BoundaryWords.gauge_cell

end BoundaryWords
end
