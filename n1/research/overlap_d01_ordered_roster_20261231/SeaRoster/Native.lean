import SeaRoster.Exact
import SeaRoster.Price

/-! A global path estimate in the original gauge weight, including every inadmissible or overfull profile. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {t D b : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (f : Fin (2*d) → Row r.geometry.n) (p : Profile U (2*d))
def atomAt (m : ℝ) : ℂ := (gaugeDensity r.beta U : ℂ) * slice f p m

def bill (t : ℝ) := density r t U * majorant (price t) d f p

include ht hu in
theorem bill_nn : 0 ≤ bill r U f p t :=
  mul_nonneg (density_nn r U ht hu) (majorant_nn (price_nn t) d f p)

theorem blank {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {F : ℝ → ℂ}
    (h : ∀ m, F m = 0) : PathBound t A C F := by
  refine ⟨hA,hC,fun m _ => by rw [h,norm_zero]; exact hA,?_⟩
  intro k q _ _ _
  simpa only [SeaChiral.length,h,sub_self,norm_zero,Finset.sum_const_zero]
    using (mul_nonneg hC hA)

include ht hu in
theorem native_path : PathBound t (bill r U f p t) (1+3*d) (atomAt r U f p) := by
  by_cases a : gaugeDensity r.beta U = 0
  · exact blank (bill_nn r U ht hu f p) (by positivity) (fun _ => by simp [atomAt,a])
  by_cases fit : Fits p
  · have ax : Active r.beta U t := ⟨a,ht,hu⟩
    have px := ActualU2ChargeOrientation.actual_pointwise_massive_positive
      r.geometry r.beta U a t ht hu
    have g := multiplier (gaugeDensity r.beta U : ℂ) (show ‖(gaugeDensity r.beta U : ℂ)‖ ≤
      gaugeDensity r.beta U by rw [Complex.norm_real,Real.norm_of_nonneg (gauge_density_nonnegative _ _)]) t
    have h := prod_path g (prod_path (spare_path a p ht.le) (smooth_bound ax f p))
    rw [← mul_assoc (spare p t),factor ax p fit px.le,← mul_assoc,zero_add] at h
    refine extend_path h ?_
    intro m hm
    unfold atomAt
    rcases hm.1.eq_or_lt with e|e
    · subst m
      rw [exact_zero r U f p a fit]
    rw [exact_pos r U f p a fit e (hm.2.trans hu)]
  exact blank (bill_nn r U ht hu f p) (by positivity)
    (fun _ => by rw [atomAt,overfull f p fit,mul_zero])

#print axioms XuGap.SeaRoster.atomAt
#print axioms XuGap.SeaRoster.bill
#print axioms XuGap.SeaRoster.bill_nn
#print axioms XuGap.SeaRoster.blank
#print axioms XuGap.SeaRoster.native_path

end XuGap.SeaRoster
