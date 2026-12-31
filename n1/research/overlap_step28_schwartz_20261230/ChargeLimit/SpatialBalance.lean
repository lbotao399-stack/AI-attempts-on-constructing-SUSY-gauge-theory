import ChargeLimit.SpatialMollifier
import SchwartzKernel.Integral

/-! Spatial convolution in the smeared datum, before a point field
is available. The calculation works for Banach-valued readings. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

open SchwartzKernel Metric
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {r : ℝ} {f g : Profile}

def translate (a : Three) (f : Profile) := f.compSubConstCLM ℂ a

lemma translate_apply (a : Three) (f : Profile) (x : Three) :
    translate a f x = f (x-a) := rfl

@[simp] lemma translate_zero (f : Profile) : translate 0 f = f := by
  ext
  rw [translate_apply,sub_zero]

lemma mollifier_compact (hr : 0 < r) : HasCompactSupport (⇑(mollifier r)) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (mollifier_support hr)

lemma translate_continuous (hf : HasCompactSupport (⇑f)) :
    Continuous fun a : Three => translate a f := by
  obtain ⟨R,hR⟩ := hf.isCompact.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine continuous_family (fun y : Three × Three => f (y.2-y.1))
    ((f.smooth ⊤).comp (contDiff_snd.sub contDiff_fst)) _ (fun _ _ => rfl) ?_
  intro a
  refine ⟨closedBall 0 (R+(‖a‖+1)),isCompact_closedBall _ _,?_⟩
  filter_upwards [continuous_norm.continuousAt (x:=a) |>.eventually
    (gt_mem_nhds (lt_add_one _))] with b hb x hx
  by_contra he
  have hu : ‖x-b‖ ≤ R := hR _ (subset_tsupport _ he)
  apply hx
  rw [mem_closedBall_zero_iff]
  exact (sub_add_cancel x b) ▸ ((norm_add_le (x-b) b).trans (add_le_add hu hb.le))

omit [CompleteSpace Y] in
lemma compact_smearing (hf : HasCompactSupport (⇑f)) {G : Three → Y} (hc : Continuous G) :
    Integrable fun x => f x • G x := by
  refine (f.continuous.smul hc).integrable_of_hasCompactSupport ?_
  exact HasCompactSupport.of_support_subset_isCompact hf.isCompact
    (fun x hx => subset_tsupport _ fun he => hx (by simp [he]))

theorem convolution (L : Profile →L[ℂ] Y)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    (∫ a, g a • L (translate a f)) = ∫ a, f a • L (translate a g) := by
  let G (a : Three) : Profile := g a • translate a f - f a • translate a g
  have hG : Continuous G :=
    (g.continuous.smul (translate_continuous hf)).sub (f.continuous.smul (translate_continuous hg))
  have hi (m : ℕ) : Integrable (fun a => sn m (G a)) := by
    refine ((continuous_sn m).comp hG).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hf.isCompact.union hg.isCompact) ?_)
    intro a ha
    by_contra hn
    have hf0 := image_eq_zero_of_notMem_tsupport (fun he => hn (Or.inl he) : a ∉ tsupport f)
    have hg0 := image_eq_zero_of_notMem_tsupport (fun he => hn (Or.inr he) : a ∉ tsupport g)
    exact ha (by simp [G,hf0,hg0])
  have hz (x : Three) : (0:Profile) x = ∫ a, G a x := by
    change (0:ℂ) = ∫ a, g a • f (x-a) - f a • g (x-a)
    rw [integral_sub (compact_smearing (G:=fun a => f (x-a)) hg (f.continuous.comp (continuous_const.sub continuous_id)))
      (compact_smearing (G:=fun a => g (x-a)) hf (g.continuous.comp (continuous_const.sub continuous_id))),eq_comm,sub_eq_zero]
    rw [← integral_sub_left_eq_self (fun a => g a • f (x-a)) volume x]
    exact integral_congr_ae (Eventually.of_forall fun a => by simp [mul_comm])
  have h := integral_clm G hG 0 hz hi L
  simp only [G,map_sub,map_smul,map_zero] at h
  rw [integral_sub (compact_smearing (G:=fun a => L (translate a f)) hg (L.continuous.comp (translate_continuous hf)))
    (compact_smearing (G:=fun a => L (translate a g)) hf (L.continuous.comp (translate_continuous hg))),sub_eq_zero] at h
  exact h

end ChargeLimit.Heat
