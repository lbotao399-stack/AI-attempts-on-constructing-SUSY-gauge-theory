import LocalBounds.Cartesian

/-! The native trace contracts slots one and three. The fixed projection uses
the opposite order in its first pair. Antisymmetry cancels this sign. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type*} [AddCommGroup V] [Module ℂ V]

theorem signed_trace (X : Tensor3 V) (u : SpinSlot) :
    spinTrace (hookSkew X) u = -D1.tr (D1.skew X) u := by
  simp only [spinTrace,hookSkew,D1.tr,D1.skew]
  module

theorem same_project (X : Tensor3 V) : hookProject X = D1.project X := by
  funext u v w
  rw [hookProject,D1.project]
  simp only [signed_trace,smul_neg,neg_sub_neg]
  rfl

theorem same_raw (F : PointMultiplet S V τ) (U : SpinStress V) (κ : ℝ) :
    F.rawTensor U κ Complex.I = D1.raw F true κ U := by
  have h : hookCoeff κ Complex.I = (D1.coeff true κ : ℂ) := by
    have hI : 4 * Complex.I * (κ:ℂ) * Complex.I = -(4 * (κ:ℂ)) := by
      linear_combination 4 * (κ:ℂ) * Complex.I_mul_I
    simp [hookCoeff,D1.coeff,D1.sign,hI,div_neg,neg_div]
  funext x y z
  rw [PointMultiplet.rawTensor,h,hookRaw,D1.raw]
  simp only [hookStar,hookExterior,HookFrame.axial,HookFrame.stress,PointMultiplet.rightHook,
    D1.d,D1.hodge,D1.eigen,D1.sign,D1.exterior,D1.J,if_true,Complex.ofReal_one,
    one_mul,map_smul,map_sub]

end XuGap.NativeSchwartz
