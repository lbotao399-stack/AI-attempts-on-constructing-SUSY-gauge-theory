import ChargeLimit.HeatProduct

/-! Separating the spatial and temporal variables with exactly the
article's product measure, also at order zero. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Physical
open scoped ContDiff
variable {k : ℕ}

def assemble (t : ℝ) (a : Three) : X := point a.ofLp + atTime t

@[simp] lemma assemble_time (t : ℝ) (a : Three) : assemble t a 3 = t := by simp [assemble]

@[simp] lemma assemble_space (t : ℝ) (a : Three) :
    spacePart (assemble t a) = a := by
  change spacePart (point a.ofLp) + spacePart (atTime t) = _
  rw [time_space,add_zero]
  ext i
  simp [spacePart]

lemma assemble_left (x : X) : assemble (x 3) (spacePart x) = x := point_atTime x

lemma assemble_smooth (t : ℝ) : ContDiff ℝ ∞ (assemble t) :=
  (contDiff_point.comp (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 => ℝ)).contDiff).add contDiff_const

def divide : X ≃ᵐ ℝ × Three :=
  ((MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (3+1) => ℝ) (Fin.last 3))).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma divide_apply (x : X) : divide x = (x 3,spacePart x) := by
  apply Prod.ext
  · rfl
  ext i
  change x ((Fin.last 3).succAbove i) = x i.castSucc
  rw [Fin.succAbove_last]

lemma divide_preserves : MeasurePreserving divide volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (3+1) => ℝ) (Fin.last 3)).comp
      (PiLp.volume_preserving_ofLp (Fin 4)))

abbrev Times (k : ℕ) := Fin k → ℝ
abbrev Places (k : ℕ) := Fin k → Three

def turn (k : ℕ) : Points k ≃ᵐ Times k × Places k :=
  (MeasurableEquiv.piCongrRight (fun _ => divide)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ Three (Fin k))

lemma turn_preserves (k : ℕ) : MeasurePreserving (turn k) volume volume :=
  (volume_measurePreserving_arrowProdEquivProdArrow ℝ Three (Fin k)).comp
    (volume_preserving_pi (f:=fun _ : Fin k => ⇑divide) (fun _ => divide_preserves))

def configuration (t : Times k) (a : Places k) : Points k := fun i => assemble (t i) (a i)

lemma turn_configuration (t : Times k) (a : Places k) :
    (turn k).symm (t,a) = configuration t a := by
  apply (turn k).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext <;> funext i
  · change t i = (divide (assemble (t i) (a i))).1
    rw [divide_apply,Prod.fst,assemble_time]
  · change a i = (divide (assemble (t i) (a i))).2
    rw [divide_apply,Prod.snd,assemble_space]

theorem integral_split {f : Points k → ℂ} (hi : Integrable f) :
    (∫ x, f x) = ∫ t : Times k, ∫ a : Places k, f (configuration t a) := by
  have hp := (turn_preserves k).symm (turn k)
  have hm := (turn k).symm.measurableEmbedding
  have hu := (hp.integrable_comp_emb hm).mpr hi
  refine (hp.integral_comp hm f).symm.trans ((integral_prod _ hu).trans ?_)
  simp only [Function.comp_apply,turn_configuration]

end ChargeLimit.Heat
