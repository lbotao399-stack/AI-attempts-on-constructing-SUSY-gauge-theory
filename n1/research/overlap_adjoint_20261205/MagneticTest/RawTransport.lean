import RawOrder

/-!
# Complex compensated columns transported along the original positive chain
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
def Chain.pass (z : Chain n m) (f : Config n → ℂ) (V : Config m) : ℂ :=
  ((z.out (fun U => (f U).re) V):ℂ) + (z.out (fun U => (f U).im) V:ℂ)*Complex.I

theorem pass_integral {m : ℕ} (z : Chain n m) {f : Config n → ℂ}
    (h : Measurable f) (i : Integrable f (linkMeasure n)) :
    Integrable (z.pass f) (linkMeasure m) ∧
    (∫ V, z.pass f V ∂linkMeasure m) = ∫ U, f U ∂linkMeasure n := by
  obtain ⟨_,a,e⟩ := chain_integral z _ (Complex.measurable_re.comp h) i.re
  obtain ⟨_,b,g⟩ := chain_integral z _ (Complex.measurable_im.comp h) i.im
  refine ⟨a.ofReal.add (b.ofReal.mul_const _),?_⟩
  simp only [Function.comp_def] at e g
  unfold Chain.pass
  rw [integral_add a.ofReal (b.ofReal.mul_const _),integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal,e,g]
  exact integral_re_add_im i

def heldDensity (b : Micro S) (z : Chain b.side S.n)
    (X Y : observables b.side) (V : Config S.n) :=
  (Real.exp (-b.u):ℂ)*z.pass (originalDensity b X Y) V

variable (b : Micro S) (z : Chain b.side S.n) (X Y : observables b.side)

theorem transported_finite : Integrable (heldDensity b z X Y) (linkMeasure S.n) :=
  (pass_integral z (original_meas b X Y).measurable (original_integrable b X Y)).1.const_mul _

theorem transported_reading :
    rawRead b X Y = (∫ V, heldDensity b z X Y V ∂linkMeasure S.n)/(b.vac.compensated:ℂ) := by
  unfold heldDensity Column.compensated
  rw [integral_const_mul,(pass_integral z (original_meas b X Y).measurable
    (original_integrable b X Y)).2,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  exact raw_integral b X Y

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pass_integral
#print axioms XuGap.MagneticGrid.transported_finite
#print axioms XuGap.MagneticGrid.transported_reading
