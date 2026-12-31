import ChargeLimit.Mass
import SchwartzKernel.Integral

/-! A local form of translation invariance. The convolution argument
follows SchwartzKernel.Proportional, using one difference with integral
zero. We do not need to construct a convolution in the Schwartz space. -/
noncomputable section
open MeasureTheory Filter Metric
open scoped Topology ContDiff
namespace ChargeLimit
variable {f g : Test} {r : ℝ}

def shiftBy (a : X) (f : Test) := f.compSubConstCLM ℂ a
@[simp] lemma shiftBy_apply (a : X) (f : Test) (x : X) : shiftBy a f x = f (x - a) := rfl

lemma shiftBy_support {a : X} {s : ℝ} (ha : ‖a‖ ≤ s)
    (hf : tsupport f ⊆ closedBall 0 r) :
    tsupport (shiftBy a f) ⊆ closedBall 0 (r+s) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  have he := mem_closedBall_zero_iff.mp (hf (subset_tsupport _ (show f (x-a) ≠ 0 from hx)))
  rw [mem_closedBall_zero_iff]
  exact (sub_add_cancel x a) ▸ ((norm_add_le (x-a) a).trans (add_le_add he ha))

lemma continuous_shiftBy (hf : tsupport f ⊆ closedBall 0 r) :
    Continuous fun a : X => shiftBy a f := by
  refine SchwartzKernel.continuous_family (fun q : X × X => f (q.2-q.1))
    ((f.smooth ⊤).comp (contDiff_snd.sub contDiff_fst)) _ (fun _ _ => rfl) ?_
  intro a
  refine ⟨closedBall 0 (r+(‖a‖+1)),isCompact_closedBall _ _,?_⟩
  filter_upwards [continuous_norm.continuousAt (x:=a) |>.eventually
    (gt_mem_nhds (show ‖a‖ < ‖a‖+1 by linarith))] with b hb
  intro x hx
  by_contra hn
  exact hx (shiftBy_support (show ‖b‖ < ‖a‖+1 from hb).le hf (subset_tsupport _ hn))

lemma compact_convolution {f g : Test} (hf : HasCompactSupport (⇑f)) (x : X) :
    Integrable fun a => f a * g (x-a) :=
  (f.continuous.mul (g.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (hf.mul_right (f':=fun a => g (x-a)))

/-- A fixed continuous linear functional need only have the required
translation symmetry on the finite region occupied by f, g and their
mutual translates. -/
theorem balance (L : Test →L[ℂ] ℂ) (hf : tsupport f ⊆ closedBall 0 r)
    (hg : tsupport g ⊆ closedBall 0 r)
    (hf' : ∀ a : X, ‖a‖ ≤ r → L (shiftBy a f) = L f)
    (hg' : ∀ a : X, ‖a‖ ≤ r → L (shiftBy a g) = L g) :
    (∫ x, g x) * L f = (∫ x, f x) * L g := by
  have cf : HasCompactSupport (⇑f) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hf
  have cg : HasCompactSupport (⇑g) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hg
  let G (a : X) : Test := g a • shiftBy a f - f a • shiftBy a g
  have hG : Continuous G :=
    (g.continuous.smul (continuous_shiftBy hf)).sub (f.continuous.smul (continuous_shiftBy hg))
  have hi (m : ℕ) : Integrable (fun a => SchwartzKernel.sn m (G a)) := by
    refine ((SchwartzKernel.continuous_sn m).comp hG).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X) r)
    intro a ha
    by_contra hn
    have hf0 : f a = 0 := Classical.byContradiction fun he => hn (hf (subset_tsupport _ he))
    have hg0 : g a = 0 := Classical.byContradiction fun he => hn (hg (subset_tsupport _ he))
    exact ha (by simp [G,hf0,hg0])
  have hz (x : X) : (0:Test) x = ∫ a, G a x := by
    change (0:ℂ) = ∫ a, g a * f (x-a) - f a * g (x-a)
    rw [integral_sub (compact_convolution cg x) (compact_convolution cf x),eq_comm,sub_eq_zero]
    rw [← integral_sub_left_eq_self (fun a => g a * f (x-a)) volume x]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp [mul_comm])
  have h := SchwartzKernel.integral_clm G hG 0 hz hi L
  have hs (a : X) : L (G a) = g a * L f - f a * L g := by
    simp only [G,map_sub,map_smul,smul_eq_mul]
    by_cases ha : ‖a‖ ≤ r
    · rw [hf' a ha,hg' a ha]
    have hf0 : f a = 0 := Classical.byContradiction fun he =>
      ha (mem_closedBall_zero_iff.mp (hf (subset_tsupport _ he)))
    have hg0 : g a = 0 := Classical.byContradiction fun he =>
      ha (mem_closedBall_zero_iff.mp (hg (subset_tsupport _ he)))
    simp [hf0,hg0]
  simp_rw [hs] at h
  rw [map_zero,integral_sub ((g.continuous.integrable_of_hasCompactSupport cg).mul_const _)
    ((f.continuous.integrable_of_hasCompactSupport cf).mul_const _),
    integral_mul_const,integral_mul_const,sub_eq_zero] at h
  exact h

end ChargeLimit
