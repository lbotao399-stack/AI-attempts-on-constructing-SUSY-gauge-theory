import ConeCovariance
import Mathlib.Analysis.Complex.AbsMax

/-! # Gluing both time orders across the imaginary axis -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z : ℂ} {r : ℝ}

def byOrder (f g : ℂ → E) (z : ℂ) : E := if 0 ≤ z.re then f z else g z

theorem axis_deriv_unique {u v : E} (hz : z.re = 0)
    (hu : HasDerivWithinAt f u {w | 0 ≤ w.re} z)
    (hv : HasDerivWithinAt f v {w | w.re ≤ 0} z) : u = v := by
  let k := fun t : ℝ => z + ↑t * Complex.I
  have ht : Tendsto k (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous k := by unfold k; fun_prop
    simpa [k] using h.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  have h0 : ∀ᶠ t in 𝓝[>] (0:ℝ), (k t).re = 0 ∧ k t ≠ z := by
    filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
    simp [k, hz, ht'.ne']
  exact tendsto_nhds_unique
    ((hasDerivWithinAt_iff_tendsto_slope.mp hu).comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, h0.mono fun t h => ⟨h.1.ge, h.2⟩⟩))
    ((hasDerivWithinAt_iff_tendsto_slope.mp hv).comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht, h0.mono fun t h => ⟨h.1.le, h.2⟩⟩))

theorem byOrder_differentiable
    (hp : ∀ w : ℂ, 0 ≤ w.re → ∃ u, HasDerivWithinAt f u {x | 0 ≤ x.re} w)
    (hm : ∀ w : ℂ, w.re ≤ 0 → ∃ v, HasDerivWithinAt g v {x | x.re ≤ 0} w)
    (he : ∀ w : ℂ, w.re = 0 → ‖w‖ < r → f w = g w) (hz : ‖z‖ < r) :
    DifferentiableAt ℂ (byOrder f g) z := by
  have hpos : 0 ≤ z.re → ∃ u, HasDerivWithinAt (byOrder f g) u {w | 0 ≤ w.re} z := by
    intro h
    obtain ⟨u, hu⟩ := hp z h
    exact ⟨u, hu.congr (fun w hw => if_pos hw) (if_pos h)⟩
  have hneg : z.re ≤ 0 → ∃ v, HasDerivWithinAt (byOrder f g) v {w | w.re ≤ 0} z := by
    intro h
    obtain ⟨v, hv⟩ := hm z h
    have heq (w : ℂ) (hw : w.re ≤ 0) (hr : ‖w‖ < r) : byOrder f g w = g w := by
      unfold byOrder
      split_ifs with hw'
      · exact he w (le_antisymm hw hw') hr
      · rfl
    refine ⟨v, hv.congr_of_eventuallyEq ?_ (heq _ h hz)⟩
    filter_upwards [self_mem_nhdsWithin,
      (continuous_norm.continuousWithinAt.eventually (gt_mem_nhds hz))] with w hw hr
    exact heq w hw hr
  rcases lt_trichotomy 0 z.re with h|h|h
  · obtain ⟨u, hu⟩ := hpos h.le
    exact (hu.hasDerivAt (Complex.continuous_re.continuousAt.eventually
      (le_mem_nhds h))).differentiableAt
  · obtain ⟨u, hu⟩ := hpos h.le
    obtain ⟨v, hv⟩ := hneg h.ge
    have huv := axis_deriv_unique h.symm hu hv
    subst v
    exact ((hu.union hv).hasDerivAt
      (Eventually.of_forall fun w => le_total 0 w.re)).differentiableAt
  · obtain ⟨v, hv⟩ := hneg h.le
    exact (hv.hasDerivAt (Complex.continuous_re.continuousAt.eventually
      (ge_mem_nhds h))).differentiableAt

#print axioms XuGap.EnergyUnits.axis_deriv_unique
#print axioms XuGap.EnergyUnits.byOrder_differentiable

end EnergyUnits
end XuGap
