import TwistedVacuum.Hop

/-! Exact site blocks of the partially twisted Hermitian Wilson operator. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

def siteBlock (x y : Site n) : Op n →ₗ[ℂ] FiberM where
  toFun M i j := M (x,i) (y,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero n] in
theorem block_chir (x y : Site n) :
    siteBlock x y chir = if y = x then fiberSpin gradingSpin else 0 := by
  rw [chir,liftSpin_block]
  ext i j
  by_cases h : y = x <;> simp [siteBlock,blockShift,h]

def term (μ : Fin 4) (k : Bool) (Z : ColorM) : FiberM :=
  fiberSpin (hopping μ k) * fiberColor Z

theorem block_forward (S : Axes) (U : Config n) (μ : Fin 4) (x y : Site n) :
    siteBlock x y (liftSpin (hopping μ true) * walk S U μ) =
      if y = advance x μ then term μ true (dressed S U μ x) else 0 := by
  rw [liftSpin_block,walk_block,blockShift_mul]
  ext i j
  by_cases h : y = advance x μ <;> simp [siteBlock,blockShift,term,advancePerm,h]

theorem block_reverse (S : Axes) (U : Config n) (μ : Fin 4) (x y : Site n) :
    siteBlock x y (liftSpin (hopping μ false) * star (walk S U μ)) =
      if x = advance y μ then term μ false (star (dressed S U μ y)) else 0 := by
  rw [liftSpin_block,walk_block,blockShift_star,blockShift_mul]
  have hh : y = (advancePerm μ).symm x ↔ x = advance y μ :=
    ((advancePerm μ).eq_symm_apply).trans eq_comm
  ext i j
  by_cases h : x = advance y μ
  · subst x
    simp only [siteBlock,LinearMap.coe_mk,AddHom.coe_mk,blockShift,Equiv.refl_trans,
      Equiv.refl_apply,if_pos (hh.mpr rfl),if_pos rfl,term,fiberColor_star]
    simp [advancePerm,retreat_advance]
  · simp [siteBlock,blockShift,h,mt hh.mp h]

def segment (S : Axes) (U : Config n) (μ : Fin 4) (x y : Site n) : FiberM :=
  (if y = advance x μ then term μ true (dressed S U μ x) else 0) +
    (if x = advance y μ then term μ false (star (dressed S U μ y)) else 0)

theorem block_formula (S : Axes) (U : Config n) (x y : Site n) :
    siteBlock x y (mixed S U) =
    (3:ℂ) • (if y = x then fiberSpin gradingSpin else 0) +
      ∑ μ, segment S U μ x y := by
  rw [split_Wilson,map_add,map_smul,block_chir,map_sum]
  simp only [motion,map_add,block_forward,block_reverse,segment]

#print axioms TwistedVacuum.siteBlock
#print axioms TwistedVacuum.block_chir
#print axioms TwistedVacuum.term
#print axioms TwistedVacuum.block_forward
#print axioms TwistedVacuum.block_reverse
#print axioms TwistedVacuum.segment
#print axioms TwistedVacuum.block_formula

end TwistedVacuum
end
