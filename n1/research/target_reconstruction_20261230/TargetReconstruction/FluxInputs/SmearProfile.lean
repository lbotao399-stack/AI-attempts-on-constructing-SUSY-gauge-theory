import TargetReconstruction.FluxInputs.Points

namespace TargetReconstruction.Flux.Smear
open MeasureTheory Filter Complex Paper
open scoped Topology ContDiff SchwartzMap
noncomputable section

abbrev X := Fin 3 → ℝ

/-- Join the time and space coordinates of a real point. -/
def join (s : ℝ) (ξ : X) : Space := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) ξ s)

/-- The coordinate assembly is smooth. -/
theorem join_smooth : ContDiff ℝ ∞ (Function.uncurry join) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [Function.uncurry, join, WithLp.ofLp_toLp, Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop

/-- Splitting off time preserves four-dimensional volume. -/
theorem split_volume (F : Space → ℂ) (hi : Integrable F) :
    (∫ x, F x) = ∫ s, ∫ ξ, F (join s ξ) := by
  let e : ℝ × X ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last 3)).symm
  have me : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm _
  let d := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ))
  have md : MeasurePreserving d :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).symm _
  have mp := md.comp me
  have emb := d.measurableEmbedding.comp e.measurableEmbedding
  rw [← mp.integral_comp emb F, Measure.volume_eq_prod,
    integral_prod (fun p => F ((d ∘ e) p)) ((mp.integrable_comp_emb emb).mpr hi)]
  change (∫ s, ∫ ξ, F (WithLp.toLp 2 ((Fin.last 3).insertNth (α := fun _ => ℝ) s ξ))) = _
  simp only [Fin.insertNth_last', join]

variable {τ r : ℝ} {h : Test} {t : ℝ → ℝ} {b : X → ℝ}

/-- The profile factors on each time slice. -/
theorem profile_eq (e : ∀ x, h x = t (x 3) * b fun i => x i.castSucc) (s : ℝ) (ξ : X) :
    h (join s ξ) = ↑(t s) * (b ξ : ℂ) := by
  rw [e]
  have hs : join s ξ 3 = s := Fin.snoc_last (α := fun _ => ℝ) s ξ
  rw [hs]
  simp only [join, WithLp.ofLp_toLp, Fin.snoc_castSucc]

/-- Both factors of a normalized profile inherit smoothness from the test function. -/
theorem profile_smooth (it : ∫ s, t s = 1) (b1 : ∀ y : X, ∑ i, y i ^ 2 ≤ r ^ 2 → b y = 1)
    (e : ∀ x, h x = t (x 3) * b fun i => x i.castSucc) :
    ContDiff ℝ ∞ t ∧ ContDiff ℝ ∞ b := by
  have d : ContDiff ℝ ∞ fun p : ℝ × X => t p.1 * b p.2 := by
    have a := Complex.reCLM.contDiff.comp ((h.smooth ⊤).comp join_smooth)
    simpa only [Function.comp_def, Function.uncurry, profile_eq e, Complex.reCLM_apply,
      mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using a
  have b0 := b1 0 (by simp [sq_nonneg])
  obtain ⟨s,hs⟩ : ∃ s, t s ≠ 0 := by
    by_contra! z
    simp [z] at it
  constructor
  · simpa [Function.comp_def,b0] using d.comp (contDiff_id.prodMk (contDiff_const (c := (0 : X))))
  · have a := (d.comp ((contDiff_const (c := s)).prodMk contDiff_id)).const_smul (t s)⁻¹
    simpa [Function.comp_def, smul_eq_mul, ← mul_assoc, hs] using a

/-- The time factor has compact support. -/
theorem time_compact (ht : ∀ s, τ < |s| → t s = 0) : HasCompactSupport t := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -τ) (b := τ)) fun s hs =>
    ht s (lt_of_not_ge fun a => hs (abs_le.mp a))

/-- The whole profile has compact support. -/
theorem profile_compact (ht : HasCompactSupport t) (hb : HasCompactSupport b)
    (e : ∀ x, h x = t (x 3) * b fun i => x i.castSucc) : HasCompactSupport h := by
  refine HasCompactSupport.intro ((IsCompact.prod ht hb).image join_smooth.continuous) fun x hx => ?_
  let ξ : X := fun i => x i.castSucc
  have eq : join (x 3) ξ = x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.snoc_last (α := fun _ => ℝ) (x 3) ξ
    · simp [join, ξ]
  rw [e]
  by_cases a : x 3 ∈ tsupport t
  · have c : ξ ∉ tsupport b := fun c => hx ⟨(x 3,ξ),⟨a,c⟩,eq⟩
    rw [show b (fun i => x i.castSucc) = 0 from image_eq_zero_of_notMem_tsupport c]
    simp
  · simp [image_eq_zero_of_notMem_tsupport a]

/-- Smearing with the profile is iterated smearing in space and time. -/
theorem split_profile (ch : HasCompactSupport h)
    (e : ∀ x, h x = t (x 3) * b fun i => x i.castSucc) {F : Space → ℂ} (d : Continuous F) :
    (∫ x, h x * F x) = ∫ s, (t s : ℂ) * ∫ ξ, (b ξ : ℂ) * F (join s ξ) := by
  rw [split_volume (fun x => h x * F x) ((h.continuous.mul d).integrable_of_hasCompactSupport ch.mul_right)]
  simp only [profile_eq e, mul_assoc, integral_const_mul]

end
end TargetReconstruction.Flux.Smear
