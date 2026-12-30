import Regularity.PhysicalPartner

/-!
# Real multiplication on the original cell space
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

variable (h : C(UnitBox,ℝ))

def multiplier : CellSpace →ₗ[ℂ] CellSpace where
  toFun := cellProduct h
  map_add' x y := by
    apply Lp.ext
    filter_upwards [product_ae h (x+y),Lp.coeFn_add x y,
      Lp.coeFn_add (cellProduct h x) (cellProduct h y),product_ae h x,product_ae h y]
      with z e a b f g
    rw [e,a,b,Pi.add_apply,Pi.add_apply,f,g,smul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [product_ae h (c • x),Lp.coeFn_smul c x,Lp.coeFn_smul c (cellProduct h x),
      product_ae h x] with z e a b f
    rw [RingHom.id_apply,e,a,b,Pi.smul_apply,Pi.smul_apply,f,smul_comm]

theorem multiplier_cont : Continuous (multiplier h) :=
  ((multiplier h).mkContinuous ‖h‖ (product_norm h)).continuous

theorem product_hermitian (x y : CellSpace) :
    conj ⟪x,multiplier h y⟫_ℂ = ⟪y,multiplier h x⟫_ℂ := by
  change conj ⟪x,cellProduct h y⟫_ℂ = ⟪y,cellProduct h x⟫_ℂ
  rw [inner_conj_symm,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [product_ae h x,product_ae h y] with z p q
  rw [p,q,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem product_partner (x : CellSpace) :
    multiplier h (cellPartner x) = cellPartner (multiplier h x) := by
  change cellProduct h (cellPartner x) = cellPartner (cellProduct h x)
  apply Lp.ext
  filter_upwards [product_ae h (cellPartner x),partner_ae x,partner_ae (cellProduct h x),
    product_ae h x] with z p q b t
  rw [p,q,b,t,fiber_smul,Complex.star_def,Complex.conj_ofReal]

theorem product_real : RealForm cellPartner (multiplier h) :=
  ⟨product_hermitian h,product_partner h⟩

#print axioms XuGap.MagneticGrid.Regularity.multiplier
#print axioms XuGap.MagneticGrid.Regularity.multiplier_cont
#print axioms XuGap.MagneticGrid.Regularity.product_hermitian
#print axioms XuGap.MagneticGrid.Regularity.product_partner
#print axioms XuGap.MagneticGrid.Regularity.product_real

end XuGap.MagneticGrid.Regularity
