import Regularity.Green
import Regularity.Glue

/-!
# The weak and smooth twisted Dirac kernels coincide for every real deformation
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


variable {X Y u v : Vec → Fiber} {ε : ℝ}

theorem Weak.congr (h : Weak ε X) (a : X =ᵐ[unitMeasure] Y) : Weak ε Y := by
  refine ⟨h.mem.ae_eq a,fun z p => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (h.annihilate z p)
  filter_upwards [a] with x hx
  rw [hx]

theorem Test.ext (p : Test u) (q : Test v) (a : u =ᵐ[unitMeasure] v) : u = v := by
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ p.smooth.continuous q.smooth.continuous
  refine ae_periodic (P:=fun x => u x = v x) ?_ a
  intro x i
  dsimp only
  rw [p.seam x i,q.seam x i,(fiber_injective _).eq_iff]

theorem Weak.regular (h : Weak ε X) :
    Test (reconstructed X) ∧ D ε (reconstructed X) = 0 ∧ reconstructed X =ᵐ[unitMeasure] X :=
  ⟨h.test,h.transfer.strong h.test,h.agree⟩

theorem weak_iff (ε : ℝ) (X : Vec → Fiber) :
    Weak ε X ↔ ∃! v, Test v ∧ D ε v = 0 ∧ v =ᵐ[unitMeasure] X := by
  constructor
  · intro h
    refine ⟨_,h.regular,?_⟩
    rintro v ⟨p,_,a⟩
    exact p.ext h.test (a.trans h.agree.symm)
  · rintro ⟨v,⟨p,b,a⟩,_⟩
    exact (p.weak b).congr a

#print axioms XuGap.MagneticGrid.Regularity.Weak.congr
#print axioms XuGap.MagneticGrid.Regularity.Test.ext
#print axioms XuGap.MagneticGrid.Regularity.Weak.regular
#print axioms XuGap.MagneticGrid.Regularity.weak_iff

end XuGap.MagneticGrid.Regularity
