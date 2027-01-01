import ChargeLimit.MIDResponse

/-! Fourth-order control when the two real endpoints are gauge related. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open Massless (value increment leading real_value)
open Thermal.Vacuum (curvature)
open DiskJet (coefficient)
variable {t : ℝ}

lemma third (T : Massless.Chart) (cut : Lattice N)
    (h : ComplexLink.length A * |t| < T.radius) :
    ‖(increment cut A t : ℂ) - ((t:ℂ)^2 * ↑(curvature cut (Tree.lift A)) +
      (t:ℂ)^3 * coefficient (value cut A) 3)‖ ≤
      (2/T.radius)^4 * (ComplexLink.length A * |t|)^4 := by
  have hz : ComplexLink.length A * ‖(t:ℂ)‖ < T.radius := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have he := (T.bounded cut A).taylor 4 hz
  obtain ⟨a,b,c⟩ := leading cut A
  simpa only [real_value T.domain cut (h.trans_le T.le),Complex.norm_real,Real.norm_eq_abs,
    Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,a,b,c,mul_zero,zero_add,one_mul,mul_pow] using he

theorem quartic (T : Massless.Chart) (cut : Lattice N)
    (h : ComplexLink.length A * |t| < T.radius)
    (e : increment cut A (-t) = increment cut A t) :
    |increment cut A t - t^2 * curvature cut (Tree.lift A)| ≤
      (2/T.radius)^4 * (ComplexLink.length A * |t|)^4 := by
  have hv := third T cut (A:=A) (t:=-t) (by rwa [abs_neg])
  rw [e,Complex.ofReal_neg,abs_neg] at hv
  have ha := third T cut h
  have hb := (norm_add_le _ _).trans (add_le_add ha hv)
  have he (x y z : ℂ) : x - ((t:ℂ)^2 * y + (t:ℂ)^3 * z) +
      (x - ((-↑t)^2 * y + (-↑t)^3 * z)) = 2 * (x - (t:ℂ)^2 * y) := by ring
  rw [he, norm_mul,Complex.norm_ofNat,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  linarith only [hb]

end ChargeLimit.HardStep
