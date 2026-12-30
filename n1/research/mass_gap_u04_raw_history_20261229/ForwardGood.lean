import XuGap.ForwardEvent

/-!
# Losing a record on an exceptional set

Keep the reduced test on the complement of the flag and put it equal
to zero on the flag. This costs the actual positive mass on each side,
once on each side, with no bound on a reverse conditional.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {S X Y : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {p : S → X} {B : Set X} {g : S → ℂ} {v : X → ℂ} {M : ℝ}

theorem flagged_difference (μ : Measure S) [IsFiniteMeasure μ] (hp : Measurable p)
    (hb : MeasurableSet B) (hg : Measurable g) (hg' : ∀ s, ‖g s‖ ≤ M)
    (hv : Measurable v) (hv' : ∀ x, ‖v x‖ ≤ M)
    (h : ∀ s, p s ∉ B → g s = v (p s)) :
    ‖(∫ s, g s ∂μ) - ∫ x, Bᶜ.indicator v x ∂μ.map p‖ ≤ M * (μ.map p).real B := by
  have hm := hv.indicator hb.compl
  have he := hp hb
  have hi := (bounded_integral μ (hv.comp hp) (fun s => hv' (p s))).indicator he.compl
  have ha : Bᶜ.indicator v ∘ p = (p ⁻¹' B)ᶜ.indicator (v ∘ p) := by
    ext s
    by_cases h1 : p s ∈ B <;> simp [h1]
  rw [integral_map hp.aemeasurable hm.aestronglyMeasurable]
  change ‖(∫ s, g s ∂μ) - ∫ s, (Bᶜ.indicator v ∘ p) s ∂μ‖ ≤ _
  rw [ha,← integral_sub (bounded_integral μ hg hg') hi]
  refine (norm_integral_le_of_norm_le ((integrable_const M).indicator he)
    (Filter.Eventually.of_forall ?_)).trans ?_
  · intro s
    by_cases hs : p s ∈ B
    · simpa [hs] using hg' s
    · simp [hs,h s hs]
  · rw [integral_indicator_const _ he,smul_eq_mul,measureReal_def,measureReal_def,
        Measure.map_apply hp hb,mul_comm]

theorem DualBound.good {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hd : DualBound (μ.map p) (ν.map p) ε)
    (hp : Measurable p) (hb : MeasurableSet B) (hg : Measurable g)
    (hg' : ∀ s, ‖g s‖ ≤ M) (hv : Measurable v) (hv' : ∀ x, ‖v x‖ ≤ M)
    (hm : 0 ≤ M) (h : ∀ s, p s ∉ B → g s = v (p s)) :
    ‖(∫ s, g s ∂μ) - ∫ s, g s ∂ν‖ ≤ M * ((μ.map p).real B + ε + (ν.map p).real B) := by
  have h1 := flagged_difference μ hp hb hg hg' hv hv' h
  have h2 := flagged_difference ν hp hb hg hg' hv hv' h
  have h3 := hd _ M hm (hv.indicator hb.compl) (fun x => by
    by_cases hx : x ∈ B
    · simpa [hx] using hm
    · simpa [hx] using hv' x)
  rw [← dist_eq_norm] at h1 h2 h3 ⊢
  rw [dist_comm] at h2
  rw [mul_add,mul_add]
  exact (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h1 h3) h2)

variable {K : Measure S → Measure Y} {L : Measure X → Measure Y}

theorem Suffix.off_flag (hk : Suffix K) (hl : Suffix L)
    (hp : Measurable p) (hb : MeasurableSet B)
    (h : ∀ s, p s ∉ B → K (Measure.dirac s) = L (Measure.dirac (p s)))
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (hd : DualBound (μ.map p) (ν.map p) ε) :
    DualBound (K μ) (K ν) ((μ.map p).real B + ε + (ν.map p).real B) := by
  intro f M hm hf hf'
  obtain ⟨g,hg,hg',h1⟩ := hk.reduce f M hf hf'
  obtain ⟨v,hv,hv',h2⟩ := hl.reduce f M hf hf'
  rw [h1 μ inferInstance,h1 ν inferInstance]
  refine hd.good hp hb hg hg' hv hv' hm ?_
  intro s hs
  have h3 := h1 (Measure.dirac s) inferInstance
  rw [h s hs,h2 _ inferInstance,integral_dirac' _ _ hv.stronglyMeasurable,
    integral_dirac' _ _ hg.stronglyMeasurable] at h3
  exact h3.symm

#print axioms XuGap.Forward.flagged_difference
#print axioms XuGap.Forward.DualBound.good
#print axioms XuGap.Forward.Suffix.off_flag

end XuGap.Forward
