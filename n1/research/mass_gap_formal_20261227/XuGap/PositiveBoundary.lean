import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Boundary uniqueness for a one-sided spectrum, Xu D.3

A preliminary time smoothing gives a complex derivative relative to the
closed upper half-plane. On a zero real interval it vanishes, so the
function pastes to zero on the other side. The result holds in any
complex Banach space, including a quotient for a simultaneous norm.
-/
noncomputable section
open Filter Topology Set
namespace XuGap

def upperEdge : Set ℂ := {z | 0 ≤ z.im}
def upperOpen : Set ℂ := {z | 0 < z.im}
def crossing (r : ℝ) : Set ℂ := {z | -r < z.re ∧ z.re < r}

theorem crossing_open (r : ℝ) : IsOpen (upperOpen ∪ crossing r) :=
  (isOpen_lt continuous_const Complex.continuous_im).union
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

theorem crossing_connected {r : ℝ} (hr : 0 < r) :
    IsPreconnected (upperOpen ∪ crossing r) := by
  have h : Convex ℝ (crossing r) := (convex_halfSpace_re_gt (-r)).inter
    (convex_halfSpace_re_lt r)
  exact (convex_halfSpace_im_gt 0).isPreconnected.union' ⟨Complex.I,
    by simp [upperOpen],by simp [crossing,hr]⟩ h.isPreconnected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ} {f : ℂ → E}

def extendEdge (f : ℂ → E) (z : ℂ) : E := if 0 ≤ z.im then f z else 0

theorem extendEdge_upper {z : ℂ} (hz : DifferentiableWithinAt ℂ f upperEdge z)
    (h : z ∈ upperEdge) : DifferentiableWithinAt ℂ (extendEdge f) upperEdge z :=
  hz.congr (fun w hw => if_pos (show 0 ≤ w.im from hw)) (if_pos h)

theorem edge_derivative_zero {x : ℝ} {v : E}
    (h : HasDerivWithinAt f v upperEdge (x : ℂ))
    (hz : ∀ y : ℝ, |y| < r → f y = 0) (hx : |x| < r) : v = 0 := by
  have ht : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x)
      (𝓝[upperEdge \ {(x : ℂ)}] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨by simp [upperEdge],fun he => (show y ≠ x from hy) (Complex.ofReal_injective he)⟩
  apply tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope.mp h).comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    ((continuous_abs.tendsto x) (gt_mem_nhds hx))] with y hy
  simp [slope_def_module,hz x hx,hz y hy]

theorem extendEdge_cross (hf : DifferentiableOn ℂ f upperEdge)
    (hz : ∀ y : ℝ, |y| < r → f y = 0) (z : ℂ) (hzr : z ∈ crossing r) (h : z.im = 0) :
    DifferentiableAt ℂ (extendEdge f) z := by
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
  have hu : z ∈ upperEdge := h.ge
  let v := derivWithin f upperEdge z
  have hv : HasDerivWithinAt f v upperEdge z := (hf z hu).hasDerivWithinAt
  have hv0 : v = 0 := edge_derivative_zero (x := z.re) (by rwa [he]) hz (abs_lt.mpr hzr)
  rw [hv0] at hv
  have ha : HasDerivWithinAt (extendEdge f) 0 upperEdge z :=
    hv.congr_of_mem (fun w hw => if_pos (show 0 ≤ w.im from hw)) hu
  let low := {w : ℂ | w.im ≤ 0}
  have hb : HasDerivWithinAt (extendEdge f) 0 (low ∩ crossing r) z := by
    refine (hasDerivAt_const z (0:E)).hasDerivWithinAt.congr_of_mem ?_ ⟨h.le,hzr⟩
    intro w hw
    unfold extendEdge
    split
    next hpos =>
      have hw0 : w.im = 0 := le_antisymm hw.1 hpos
      have hw' : (w.re : ℂ) = w := Complex.ext rfl (by simp [hw0])
      exact hw' ▸ hz w.re (abs_lt.mpr hw.2)
    · rfl
  refine ((ha.union hb).hasDerivAt ?_).differentiableAt
  have ho : IsOpen (crossing r) := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  apply mem_of_superset (ho.mem_nhds hzr)
  intro w hw
  rcases le_total 0 w.im with hw' | hw'
  · exact Or.inl hw'
  · exact Or.inr ⟨hw',hw⟩

theorem extendEdge_differentiable (hf : DifferentiableOn ℂ f upperEdge)
    (hz : ∀ y : ℝ, |y| < r → f y = 0) :
    DifferentiableOn ℂ (extendEdge f) (upperOpen ∪ crossing r) := by
  intro z h
  rcases lt_trichotomy 0 z.im with hp | hp | hp
  · have hu : upperEdge ∈ 𝓝 z :=
      mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hp)
        (fun w hw => (show 0 < w.im from hw).le)
    exact ((extendEdge_upper (hf z hp.le) hp.le).differentiableAt hu).differentiableWithinAt
  · exact (extendEdge_cross hf hz z (h.resolve_left (show ¬ 0 < z.im from not_lt.mpr hp.ge)) hp.symm
      ).differentiableWithinAt
  · have he : extendEdge f =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hp] with w hw
      exact if_neg (not_le.mpr hw)
    exact (differentiableAt_const (0:E) |>.congr_of_eventuallyEq he).differentiableWithinAt

variable [CompleteSpace E]

theorem one_sided_unique (hf : DifferentiableOn ℂ f upperEdge)
    (hr : 0 < r) (hz : ∀ y : ℝ, |y| < r → f y = 0) (x : ℝ) : f x = 0 := by
  have ha := (extendEdge_differentiable hf hz).analyticOnNhd (crossing_open r)
  have h₀ : -Complex.I ∈ upperOpen ∪ crossing r := Or.inr (by simp [crossing,hr])
  have he : extendEdge f =ᶠ[𝓝 (-Complex.I)] (fun _ => 0) := by
    have hi : (-Complex.I).im < 0 := by simp
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hi] with w hw
    exact if_neg (not_le.mpr hw)
  have hb := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (crossing_connected hr) h₀ he
  let p := fun t : ℝ => (x : ℂ) + t * Complex.I
  have hp : Tendsto p (𝓝[>] 0) (𝓝[upperEdge] (x : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous p := by unfold p; fun_prop
      simpa [p] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp [p,upperEdge, (show 0 < t from ht).le]
  apply tendsto_nhds_unique ((hf (x : ℂ) (by simp [upperEdge])).continuousWithinAt.tendsto.comp hp)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < (p t).im := by simpa [p] using (show 0 < t from ht)
  have h := hb (show p t ∈ upperOpen ∪ crossing r from Or.inl ht')
  simpa only [extendEdge,if_pos ht'.le,Function.comp_apply] using h.symm

#print axioms XuGap.crossing_open
#print axioms XuGap.crossing_connected
#print axioms XuGap.extendEdge_upper
#print axioms XuGap.edge_derivative_zero
#print axioms XuGap.extendEdge_cross
#print axioms XuGap.extendEdge_differentiable
#print axioms XuGap.one_sided_unique

end XuGap
