import Recon.Proof.FormLinear

/-! # The nodes `FormAtWords` and `FormStar`

A continuous density of a word near time zero is unique. So it is the function in `Represents`, and at the point zero it is a matrix element of the form.
The reflected word has the reflected density. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

theorem slab_open (ε : ℝ) : IsOpen {x : E4 | |x 0| < ε} := isOpen_lt (by fun_prop) continuous_const

/-- Continuous functions on an open set are determined by their integrals against test functions. -/
theorem open_unique {O : Set E4} (hO : IsOpen O) {v : E4 → ℂ} (cv : ContinuousOn v O)
    (h : ∀ f : Test, HasCompactSupport f → tsupport f ⊆ O → ∫ x, f x * v x = 0) : ∀ x ∈ O, v x = 0 := by
  have z := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := v) (cv.locallyIntegrableOn hO.measurableSet) fun g gd gs gO => by
    have fs : HasCompactSupport fun x => ((g x : ℝ) : ℂ) := gs.comp_left (g := Complex.ofReal) rfl
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => Complex.real_smul)) (h (HasCompactSupport.toSchwartzMap fs (Complex.ofRealCLM.contDiff.comp gd)) fs ?_)
    exact (closure_mono (Function.support_comp_subset (g := Complex.ofReal) rfl g)).trans gO
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (f := v) (g := fun _ => 0) ((ae_restrict_iff' hO.measurableSet).2 z) hO cv continuousOn_const

/-- Continuous densities on the slab are determined by their integrals. -/
theorem slab_unique {ε : ℝ} {v w : E4 → ℂ} (cv : ContinuousOn v {x | |x 0| < ε}) (cw : ContinuousOn w {x | |x 0| < ε})
    (h : ∀ f : Test, HasCompactSupport f → (∀ x ∈ tsupport f, |x 0| < ε) → ∫ x, f x * v x = ∫ x, f x * w x) :
    ∀ x : E4, |x 0| < ε → v x = w x := fun x hx => by
  refine sub_eq_zero.1 (open_unique (slab_open ε) (cv.sub cw) (fun f c s => ?_) x hx)
  rw [← sub_eq_zero.2 (h f c s), ← integral_sub (slab_integrable cv c s) (slab_integrable cw c s)]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_sub _ _ _)

/-- `(t, y) ↦ U(y) e^{-tH} v` is continuous for `t > 0`. -/
theorem heat_continuousOn {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H} {κ : ℝ → Test}
    (hl : HeatLaws U κ) (v : H) {t : E4 → ℝ} {y : E4 → E4} {s : Set E4} (ct : ContinuousOn t s) (cy : ContinuousOn y s) (pos : ∀ x ∈ s, 0 < t x) :
    ContinuousOn (fun x => heat U κ (t x) (U.trans (y x) v)) s := by
  have e : (fun x => heat U κ (t x) (U.trans (y x) v)) = fun x => U.trans (y x) (heat U κ (t x) v) := funext fun x => hl.trans _ _ _
  rw [e]
  intro a ha
  have h1 : Tendsto (fun x => heat U κ (t x) v) (𝓝[s] a) (𝓝 (heat U κ (t a) v)) := (hl.deriv _ (pos a ha) v).continuousAt.tendsto.comp (ct a ha)
  have h2 : Tendsto (fun x => U.trans (y x) (heat U κ (t a) v)) (𝓝[s] a) (𝓝 (U.trans (y a) (heat U κ (t a) v))) :=
    ((U.trans_continuous _).tendsto _).comp (cy a ha)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at *
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) (by simpa using h1.add h2)
  calc _ = ‖U.trans (y x) (heat U κ (t x) v - heat U κ (t a) v) + (U.trans (y x) (heat U κ (t a) v) - U.trans (y a) (heat U κ (t a) v))‖ := by
        rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (by rw [LinearIsometryEquiv.norm_map])

theorem formAtWords (hH : HeatCalculus) : FormAtWords Label := by
  intro S G o ax K U ac sp κ hκ V P pP rP ε hε F F₁ F' L L₁ pF mF rF pL mL w cw hw
  have hl := hH K.H U sp κ hκ
  have csp : Continuous fun x : E4 => -space x := by unfold space; fun_prop
  have c (s : ℝ) (v : K.H) (hs : s = 1 ∨ s = -1) : ContinuousOn (fun x : E4 => heat U κ (ε + s * x 0) (U.trans (-space x) v)) {x | |x 0| < ε} :=
    heat_continuousOn hl v (by fun_prop) csp.continuousOn fun x (hx : |x 0| < ε) => by
      obtain ⟨a, b⟩ := abs_lt.1 hx
      rcases hs with rfl | rfl <;> linarith
  have key := slab_unique cw (w := fun x => ⟪heat U κ (ε + x 0) (U.trans (-space x) (K.cls F)), P ε (heat U κ (ε - x 0) (U.trans (-space x) (K.cls L)))⟫_ℂ)
    (by simpa [sub_eq_add_neg] using (c 1 (K.cls F) (.inl rfl)).inner (𝕜 := ℂ) ((P ε).continuous.comp_continuousOn (c (-1) (K.cls L) (.inr rfl))))
    fun h ch s => by rw [← hw h ch s, rP ε hε F F₁ F' L L₁ pF mF rF pL mL h ch s]
  refine ⟨key, ?_⟩
  have z : space 0 = 0 := by simp [space]
  rw [key 0 (by simpa using hε)]
  simp only [z, neg_zero, PiLp.zero_apply, add_zero, sub_zero]
  have t0 (v : K.H) : U.trans 0 v = v := (U.trans 0).injective (by rw [← U.trans_add, add_zero])
  rw [t0, t0]
  rw [hl.symm ε hε, two_mul, ← pP.heat ε ε hε hε]

/-! ### The adjoint label -/

/-- `flip` as an isometry. -/
def flipE : E4 ≃ₗᵢ[ℝ] E4 :=
  ⟨WordSpaceForm.flipL.toLinearEquiv, fun x => by
    change ‖FieldNodes.flip x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_four]
    simp [FieldNodes.flip, e0, two_mul]⟩

open WordSpaceForm One in
/-- The labels at the end of an ordered word may be replaced by their double adjoints. -/
theorem val_star_star {S : Schwinger Label} {G : Points Label} {o : Ops Label} (ax : Axioms S G o) {l m : Wd Label} (e : Ordered (l ++ m)) :
    val S (l ++ m.map fun p => (o.star (o.star p.1), p.2)) = val S (l ++ m) := by
  have a : (l ++ m.map fun p => (o.star (o.star p.1), p.2)).length = (l ++ m).length := by simp
  rw [val_length _ a.symm]
  have key : ∀ j : Fin (l ++ m).length,
      ((l ++ m.map fun p => (o.star (o.star p.1), p.2)).get (j.cast a.symm)).2 = ((l ++ m).get j).2 ∧
      ((l ++ m.map fun p => (o.star (o.star p.1), p.2)).get (j.cast a.symm)).1 - ((l ++ m).get j).1 ∈ null G := by
    intro j
    simp only [List.get_eq_getElem, Fin.coe_cast, List.getElem_append, List.getElem_map]
    split
    · exact ⟨rfl, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨rfl, ax.refl.star_star _⟩
  simp only [fun j => (key j).1]
  exact smeared_congr ax.points _ _ (WordSpaceForm.timeOrdered e) fun j => (key j).2

open WordSpaceForm in
theorem formStar (hD : WordDensity Label) (hA : FormAtWords Label) : FormStar Label := by
  intro S G o ax K U ac sp κ hκ V P Q pP pQ rP rQ ε hε
  suffices e : P ε = (Q ε).adjoint from fun u v => by rw [e, ContinuousLinearMap.adjoint_inner_right]
  refine Recon.Label.ext_words fun F L pF pL => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (Q ε _)]
  have e : 2 * (ε / 2) = ε := by ring
  have h2 : 0 < ε / 2 := by linarith
  have mv (F : Wd Label) : Moved (ε • e0) F (Near.shw (ε • e0) F) := Near.shw_moved _ F
  have mv' (F : Wd Label) : Moved ((2 * (ε / 2)) • e0) F (Near.shw (ε • e0) F) := by rw [e]; exact mv F
  have small {x : E4} (h : |x 0| < ε / 2) : |x 0| < ε := by linarith
  set F₁ := Near.shw (ε • e0) F
  set L₁ := Near.shw (ε • e0) L
  obtain ⟨w, cw, hw⟩ := hD S G o ax V ε hε F _ _ L _ pF (mv F) (reflected o F₁) pL (mv L)
  have cw' := cw.continuousOn.mono fun x (h : |x 0| < ε / 2) => small h
  have f0 (x : E4) : (FieldNodes.flip x) 0 = -x 0 := by simp [FieldNodes.flip, e0]; ring
  have eP := (hA S G o ax K U ac sp κ hκ V P pP rP (ε / 2) h2 F _ _ L _ pF (mv' F) (reflected o F₁) pL (mv' L) w cw'
    fun h c s => hw h c fun x hx => small (s x hx)).2
  have eQ := (hA S G o ax K U ac sp κ hκ _ Q pQ rQ (ε / 2) h2 L _ _ F _ pL (mv' L) (reflected o L₁) pF (mv' F) (fun x => conj (w (FieldNodes.flip x)))
    (continuous_conj.comp_continuousOn (cw'.comp flip_continuous.continuousOn fun x (hx : |x 0| < ε / 2) => by
      show |(FieldNodes.flip x) 0| < ε / 2
      rwa [f0, abs_neg])) fun h c s => by
    have s' : ∀ x ∈ tsupport (refl h), |x 0| < ε := fun x hx => by
      have := s _ (refl_support h x hx)
      rw [f0, abs_neg] at this; exact small this
    have O := Recon.Label.slab_ordered hε pF (mv F) (reflected o F₁) pL (mv L) V (refl_compact c) s'
    have O' := Recon.Label.slab_ordered hε pL (mv L) (reflected o L₁) pF (mv F) (o.star V) c fun x hx => small (s x hx)
    have r := ax.refl.real _ _ O (reflected o _)
    have q : rw' o (rw' o F₁ ++ (V, refl h) :: L₁) = (rw' o L₁ ++ [(o.star V, h)]) ++ F₁.map fun p => (o.star (o.star p.1), p.2) := by
      rw [rw_append, rw_rw, show (V, refl h) :: L₁ = [(V, refl h)] ++ L₁ from rfl, rw_append]
      simp [rw', refl_refl]
    rw [q, val_star_star ax (by simpa using O'), hw _ (refl_compact c) s', ← integral_conj] at r
    rw [show rw' o L₁ ++ (o.star V, h) :: F₁ = (rw' o L₁ ++ [(o.star V, h)]) ++ F₁ by simp, r,
      ← flipE.measurePreserving.integral_comp flipE.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show conj (refl h (FieldNodes.flip x) * _) = _
    simp only [map_mul, refl_apply, FieldNodes.flip_flip, conj_conj]
    rfl).2
  rw [e] at eP eQ
  have z : FieldNodes.flip 0 = 0 := by simp [FieldNodes.flip]
  rw [← eP, ← eQ, z, conj_conj]

end Recon
