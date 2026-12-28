import D4Bridge.OrdinaryWindow

/-! For each compact generator the large-radius stress action is constant
for all admissible test profiles. This step does not identify the constant. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ContDiff ENat
variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {K : Set Momentum} {r R : ℝ}

theorem change_window (hr : 0 < r) {h : ℝ → ℝ} {φ : Spatial → ℝ}
    (hc : ContDiff ℝ ∞ h) (ht : ∀ t, r < |t| → h t = 0)
    (ho : ∀ y, ‖y‖ ≤ 2*r → φ y = 1) (hz : ∀ y, 3*r ≤ ‖y‖ → φ y = 0)
    {f : HookFn} (hf : ∀ x, f.val x = φ (spatialPart x) * h (timePart x)) :
    tsupport (f - ordinaryWindow r h hc).val ⊆ hookShell r := by
  refine closure_minimal ?_ (hookShell_compact r).isClosed
  intro x hx
  change f.val x - (ordinaryWindow r h hc).val x ≠ 0 at hx
  rw [hf,ordinary_value] at hx
  refine ⟨⟨le_of_not_gt ?_,le_of_not_gt ?_⟩,le_of_not_gt ?_⟩
  · intro h'
    simp [ht _ h'] at hx
  · intro h'
    rw [hz _ h'.le,hookChi_zero hr x h'.le,sub_self] at hx
    exact hx rfl
  · intro h'
    rw [ho _ h'.le,hookChi_one hr x h'.le,sub_self] at hx
    exact hx rfl

theorem ordinary_profiles (B : RaisedStress Y K) (hk : IsCompact K) :
    ∃ P : HookIdx → Y, ∀ᶠ r in atTop, StressLaw B P r ∧
      ∀ j, B.T j 0 (fixedWindow r) = P j := by
  obtain ⟨ρ,hρ⟩ := cone_of_compact hk
  let b := max 1 (2*ρ + 1)
  have hb : 1 ≤ b := le_max_left _ _
  have h2 : 2*ρ < b := lt_of_lt_of_le (by linarith : 2*ρ < 2*ρ+1) (le_max_right _ _)
  let P := fun j => B.T j 0 (fixedWindow b)
  have ha := ordinary_stable B hρ hb h2
  refine ⟨P,?_⟩
  filter_upwards [eventually_gt_atTop (2*b),hookShell_eventual hk] with r hr hs
  have hp : 0 < r := by linarith
  have he (h : ℝ → ℝ) (hc : ContDiff ℝ ∞ h) (ht : Function.support h ⊆ Icc (-r) r)
      (hm : (∫ t, h t) = 1) (j : HookIdx) : B.T j 0 (ordinaryWindow r h hc) = P j :=
    (lowered_time B j _).symm.trans (ha r hp hr h hc ht hm (timeProfile h hc)
      (fun _ => rfl) j)
  refine ⟨?_,he fixedTime fixedTimeBump.contDiff_normed (fixed_support (by linarith))
    fixedTimeBump.integral_normed⟩
  intro h φ hc _ ht hm ho hz f hf j
  have ha' := change_window hp hc ht ho hz hf
  have hb' : HasCompactSupport (f - ordinaryWindow r h hc).val :=
    (hookShell_compact r).of_isClosed_subset (isClosed_tsupport _) ha'
  have h0 := B.locality j 0 _ hb' (fun x hx => hs x (ha' hx))
  rw [map_sub,sub_eq_zero] at h0
  refine h0.trans (he h hc ?_ hm j)
  exact fun t ht' => abs_le.mp (le_of_not_gt fun e => ht' (ht t e))

#print axioms XuGap.NativeSchwartz.change_window
#print axioms XuGap.NativeSchwartz.ordinary_profiles
end XuGap.NativeSchwartz
