import Regularity.Operator

/-!
# The annihilator of the original test operator in the physical Hilbert space
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


abbrev HCell := Lp Fiber 2 unitMeasure

variable {u v : Vec → Fiber} {ε : ℝ}

theorem Test.mem (p : Test u) : MemLp u 2 unitMeasure := by
  obtain ⟨c,b⟩ := (isCompact_Icc (a:=(0:Vec)) (b:=1)).exists_bound_of_continuousOn
    p.smooth.continuous.continuousOn
  letI : IsProbabilityMeasure unitMeasure := unitMeasure_probability
  refine (memLp_const c).mono' p.smooth.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_cell] with x hx
  exact b x (in_box hx)

def cellOf (p : Test u) : HCell := p.mem.toLp u

theorem cell_eq (p : Test u) : cellOf p =ᵐ[unitMeasure] u := p.mem.coeFn_toLp

def weakSpace (ε : ℝ) : Submodule ℂ HCell where
  carrier := {X | ∀ v, ∀ p : Test v, ⟪X,cellOf (p.dirac ε)⟫_ℂ = 0}
  zero_mem' := fun _ _ => inner_zero_left _
  add_mem' := fun a b v p => by rw [inner_add_left,a v p,b v p,add_zero]
  smul_mem' := fun t _ a v p => by rw [inner_smul_left,a v p,mul_zero]

theorem hilbert_weak (ε : ℝ) (X : HCell) :
    X ∈ weakSpace ε ↔ Weak ε X := by
  have t (v : Vec → Fiber) (p : Test v) :
      ⟪X,cellOf (p.dirac ε)⟫_ℂ = ∫ x, ⟪X x,D ε v x⟫_ℂ ∂unitMeasure := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [cell_eq (p.dirac ε)] with x h
    rw [h]
  constructor
  · intro a
    exact ⟨Lp.memLp X,fun v p => (t v p).symm.trans (a v p)⟩
  intro h v p
  exact (t v p).trans (h.annihilate v p)

theorem membership (p : Test v) :
    cellOf p ∈ weakSpace ε ↔ harmonic ε v := by
  rw [hilbert_weak,harmonic_iff]
  exact ⟨fun h => (h.congr (cell_eq p)).strong p,fun a => (p.weak a).congr (cell_eq p).symm⟩

#print axioms XuGap.MagneticGrid.Regularity.HCell
#print axioms XuGap.MagneticGrid.Regularity.Test.mem
#print axioms XuGap.MagneticGrid.Regularity.cellOf
#print axioms XuGap.MagneticGrid.Regularity.cell_eq
#print axioms XuGap.MagneticGrid.Regularity.weakSpace
#print axioms XuGap.MagneticGrid.Regularity.hilbert_weak
#print axioms XuGap.MagneticGrid.Regularity.membership

end XuGap.MagneticGrid.Regularity
