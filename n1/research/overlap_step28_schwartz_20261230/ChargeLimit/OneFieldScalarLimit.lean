import ChargeLimit.OneFieldPositive

/-! A vacuum residual is measured by a single squared norm. Its convergence controls every fixed matrix entry, including entries selected using the law itself. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.OneField
open Physical GNS Spectrum Ordered
variable {T : QuantumTheory} {W : SectorBase T} {m : Word → ℂ}
variable {B : TestFamily} {z y w : ℂ}

open Realization
variable {x : ℕ → Fit}

lemma norm_error (W : SectorBase T) (i : B.Insertion) (x : Fit) :
    atFit (vacuumNumber (kinBase W)) (some (.inl i)) x =
      (‖(Moment.operator i.1 i.2.1 (x 0) (x 1) (x 2) 1 i.2.2 T
        (vacuum (kinBase W)) : T.H)‖^2 : ℝ) := by
  have he : B.decode [] = [] := rfl
  have hv : vec (kinBase W) [] = vacuum (kinBase W) := rfl
  simp only [atFit,read,Ward.error,he,square_eval W,← domainEval_val,Ward.equation_eval,
    domainEval_ket,hv]

lemma controls (W : SectorBase T) (c : Clause B) (u : T.domain)
    (h : Tendsto (fun n => atFit (vacuumNumber (kinBase W)) c (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => formula (kinBase W) (c,u) (x n 0) (x n 1) (x n 2) 1) atTop (𝓝 0) := by
  rcases c with _|i|q
  · exact h
  · let y : ℕ → T.H := fun n =>
      Moment.operator i.1 i.2.1 (x n 0) (x n 1) (x n 2) 1 i.2.2 T (vacuum (kinBase W))
    have ha : Tendsto (fun n => ‖y n‖^2) atTop (𝓝 0) := by
      have hh := h.congr' (Eventually.of_forall fun j => norm_error W i (x j))
      simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using
        (Complex.continuous_re.tendsto _).comp hh
    have hy : Tendsto y atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ha.sqrt)
    have hf := Physical.supported.compact (B.inside _ i.2.1.property)
    simp only [formula,Moment.operator_value W _ _ _ hf,element]
    simpa only [inner_zero_right] using (tendsto_const_nhds (x:=(u:T.H))).inner (𝕜:=ℂ) hy
  exact h

def selected (V : Kinematics T) (s : Finset (Clause B × T.domain)) (x : Fit) :
    ↥s → ℂ := fun q => formula V q.val (x 0) (x 1) (x 2) 1

lemma Approx.selected (W : SectorBase T) (h : Approx B (vacuumNumber (kinBase W)))
    (s : Finset (Clause B × T.domain)) (hs : s.card ≤ 6) :
    ∃ x : ℕ → Fit, Tendsto (OneField.selected (kinBase W) s ∘ x) atTop (𝓝 0) := by
  classical
  obtain ⟨x,hx⟩ := h.sequence (s.image Prod.fst) (Finset.card_image_le.trans hs)
  refine ⟨x,tendsto_pi_nhds.mpr ?_⟩
  rintro ⟨⟨c,u⟩,hu⟩
  exact controls W c u (hx _ (Finset.mem_image_of_mem _ hu))

end ChargeLimit.OneField
