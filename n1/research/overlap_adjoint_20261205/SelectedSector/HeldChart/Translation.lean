import HeldChart.Logarithm
import Mathlib.MeasureTheory.Function.Jacobian

/-! Right translation in exponential coordinates. The equation holds on a neighborhood, so its derivative is available even at a chosen support boundary. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

def translation (V : SU2) (x : Fin 3 → ℝ) :=
  logarithm (fundamental (link x * V))

theorem translate (V : SU2) :
    ContDiff ℝ ∞ (translation V) :=
  smooth_log.comp ((smooth_exp.comp lie.contDiff).mul (contDiff_const (c := fundamental V)))

theorem original : ∀ᶠ x in 𝓝 0, translation 1 x = x := by
  simpa only [translation,mul_one] using log_link

def regular (U : SU2) := ∀ᶠ W in 𝓝 U, link (logarithm (fundamental W)) = W

theorem near_one : ∀ᶠ U in 𝓝 1, regular U := eventually_eventually_nhds.mpr link_log

theorem held_near {x : Fin 3 → ℝ} {V : SU2} (h : regular (link x * V)) :
    ∀ᶠ y in 𝓝 x, link (translation V y) = link y * V :=
  ((continuous_link.mul (continuous_const (y := V))).tendsto x).eventually h

theorem inject {V : SU2} {s : Set (Fin 3 → ℝ)}
    (protect : ∀ x ∈ s, logarithm (fundamental (link x)) = x)
    (h : ∀ x ∈ s, regular (link x * V)) : Set.InjOn (translation V) s := by
  intro x hx y hy eq
  have e : link x = link y := mul_right_cancel
    ((held_near (h x hx)).self_of_nhds.symm.trans
      ((congrArg link eq).trans (held_near (h y hy)).self_of_nhds))
  rw [← protect x hx, e, protect y hy]

def volumeFactor (x : Fin 3 → ℝ) := (fderiv ℝ (translation (link x)⁻¹) x).det

theorem origin_volume : volumeFactor 0 = 1 := by
  unfold volumeFactor
  have e : translation 1 =ᶠ[𝓝 0] id := original
  rw [link_zero,inv_one,e.fderiv_eq,fderiv_id]
  exact LinearMap.det_id

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.translation
#print axioms XuGap.HeldChart.translate
#print axioms XuGap.HeldChart.original
#print axioms XuGap.HeldChart.regular
#print axioms XuGap.HeldChart.near_one
#print axioms XuGap.HeldChart.held_near
#print axioms XuGap.HeldChart.inject
#print axioms XuGap.HeldChart.volumeFactor
#print axioms XuGap.HeldChart.origin_volume
