import Regularity.Partner
import CellKernel

/-!
# Quaternionic structure on the limiting projection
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


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

theorem fiber_partner_twice (v : Fiber) : fiberPartner (fiberPartner v) = -v := by
  change fiberPartner (-physicalJ v) = -v
  rw [←zero_sub,fiber_sub,fiber_zero,zero_sub]
  rw [fiberPartner,physicalJ_square,neg_neg]

theorem field_partner_twice (x : CellSpace) : cellPartner (cellPartner x) = -x := by
  apply Lp.ext
  filter_upwards [partner_ae (cellPartner x),partner_ae x,Lp.coeFn_neg x] with z b h p
  rw [b,h,p,Pi.neg_apply,fiber_partner_twice]

theorem field_partner_anti (x y : CellSpace) :
    ⟪cellPartner x,cellPartner y⟫_ℂ = conj ⟪x,y⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards [partner_ae x,partner_ae y] with z u v
  rw [u,v,fiberPartner,fiberPartner,inner_neg_left,inner_neg_right,neg_neg,physicalJ_anti]
  rfl

theorem original_partner (s : Selection) : Partner (continuumSpace s) cellPartner :=
  ⟨field_partner_twice,field_partner_anti,limit_stable s⟩

theorem paired_frame (q : FixedLines s x y) : Lines (continuumSpace s) cellPartner x y :=
  ⟨q.left,q.right,q.un,q.vn,q.uv,q.uj⟩

#print axioms XuGap.MagneticGrid.Regularity.fiber_partner_twice
#print axioms XuGap.MagneticGrid.Regularity.field_partner_twice
#print axioms XuGap.MagneticGrid.Regularity.field_partner_anti
#print axioms XuGap.MagneticGrid.Regularity.original_partner
#print axioms XuGap.MagneticGrid.Regularity.paired_frame

end XuGap.MagneticGrid.Regularity
