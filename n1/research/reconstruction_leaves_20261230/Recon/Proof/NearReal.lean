import Recon.Proof.WordHeat
import Recon.Proof.NearShift
import GoT.Proof.TransferSupport

/-! # The node `NearReal`

`[F_τ] = e^{-τH} [F]` by `WordHeat`. The heat operator and the field move to the other side, there the vector `[L]` is an average of vectors at
Euclidean points, and `PointField.step` with `σ = τ` gives the vectors with one more point. The rest is a translation by `τ` and Fubini. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon
namespace Near

/-- The heat operator is symmetric. -/
theorem heat_symm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : PoincareRep H)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ → Test} (hκ : IsHeat κ) {σ : ℝ} (hσ : 0 < σ) (v w : H) :
    ⟪Band.smear U (κ σ) v, w⟫_ℂ = ⟪v, Band.smear U (κ σ) w⟫_ℂ := by
  obtain ⟨β, b, e⟩ := hκ
  have c : Band.smear U (GoT.TransferSupport.cj (GoT.TransferSupport.rf (κ σ))) = Band.smear U (κ σ) :=
      smear_congr_cone U sp fun p hp => by
    rw [GoT.TransferSupport.symbol_cj, GoT.TransferSupport.symbol_rf, neg_neg, e σ hσ, b p hp, one_mul, ← Complex.exp_conj, map_neg, conj_ofReal]
  exact (Smear.smear_adjoint U (κ σ) (GoT.TransferSupport.cj (GoT.TransferSupport.rf (κ σ))) (fun _ => rfl) v w).trans
    (congrArg (fun T : H →L[ℂ] H => ⟪v, T w⟫_ℂ) c)

/-- A word is determined by its translate. -/
theorem moved_eq {y : E4} {l l' : Wd} (h : Moved y l l') : l = shw (-y) l' := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [shw, List.map_cons, ← shw, ← ih]
    congr 1
    refine Prod.ext h.1.symm (SchwartzMap.ext fun x => ?_)
    rw [sh_apply, sub_neg_eq_add]; exact (h.2 x).symm

theorem shw_word {k : ℕ} (y : E4) (V : Fin k → Label) (f : Fin k → Test) : shw y (word V f) = word V fun j => sh y (f j) := by
  rw [shw, word, List.map_ofFn]; rfl

/-- The points of the supports of a positive word are at increasing positive times. -/
theorem support_later {k : ℕ} {V : Fin k → Label} {f : Fin k → Test} (h : Positive (word V f)) :
    (Set.univ.pi fun j => tsupport (f j)) ⊆ later k := fun x hx =>
  ⟨fun i j ij => List.pairwise_ofFn.mp h.1.2 ij _ (hx i trivial) _ (hx j trivial),
    fun j => h.2 (V j, f j) (by simpa [word, List.mem_ofFn] using ⟨j, rfl, rfl⟩) _ (hx j trivial)⟩

theorem upAll_euclid {k : ℕ} (τ : ℝ) (y : Fin k → E4) : upAll τ (euclid y) = euclid (y + fun _ => τ • e0) := by
  funext j μ
  by_cases h : μ = 0
  · subst h; simp [upAll, euclid, e0, add_mul]
  · simp [upAll, euclid, e0, h, EuclideanSpace.single_apply]

end Near

open Near

/-- **The node `NearReal`.** -/
theorem nearReal (hW : WordHeat) : NearReal := by
  intro S G o ax K U Ω φ a q c κ hκ A pA k V av F Fτ L pF pL f pf τ t0 mF mL h ch v hv
  have sp : U.SpectrumIn forwardCone := c.spectrum
  let y0 : Fin k → E4 := fun _ => τ • e0
  let f' : Fin k → Test := fun j => sh (-(τ • e0)) (f j)
  have eL : L = word (fun j => V j.succ) f' := by rw [moved_eq mL, shw_word]
  rw [eL] at pL hv
  have cf (j) : HasCompactSupport (f j) := pf.1.1 (V j.succ, f j) (by simpa [word, List.mem_ofFn] using ⟨j, rfl, rfl⟩)
  have cf' (j) : HasCompactSupport (f' j) := sh_compact (cf j)
  -- products of test functions
  have cp (g : Fin k → Test) : Continuous fun y : Fin k → E4 => ∏ j, g j (y j) :=
    continuous_finset_prod _ fun j _ => (g j).continuous.comp (continuous_apply j)
  have p0 (g : Fin k → Test) (y : Fin k → E4) (hy : y ∉ Set.univ.pi fun j => tsupport (g j)) : ∏ j, g j (y j) = 0 := by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
    obtain ⟨j, hj⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_nmem_tsupport hj)
  let M : E4 → (Fin k → E4) → ℂ := fun x y => ⟪K.cls F, (A (k + 1) V (Fin.cons (up τ x) (euclid y)) : K.H)⟫_ℂ
  -- the heat operator and the field on the other side
  let s : U.smooth := Energy.act U (κ τ) ⟨K.cls F, q.smooth F pF⟩
  have es : (s : K.H) = K.cls Fτ := (hW S G o ax K U a sp κ hκ τ t0 F Fτ pF mF).symm
  let t : U.smooth := φ (o.star (V 0)) (GoT.TransferSupport.cj h) s
  have et (u : U.smooth) : ⟪(t : K.H), (u : K.H)⟫_ℂ = ⟪(s : K.H), (φ (V 0) h u : K.H)⟫_ℂ :=
    (c.laws.field_star (V 0) h (GoT.TransferSupport.cj h) (fun _ => rfl) u s).symm
  have val (y : Fin k → E4) (hy : y ∈ Set.univ.pi fun j => tsupport (f' j)) :
      ⟪(t : K.H), (A k (fun j => V j.succ) (euclid y) : K.H)⟫_ℂ = ∫ x, h x * M x (y + y0) := by
    rw [et]
    have := pA.step k V h ch τ t0 (euclid y) (euclid_memP (support_later pL hy)) (K.cls F)
    rw [upAll_euclid] at this
    exact (heat_symm U sp hκ t0 _ _).trans this.symm
  have iA : Integrable fun y : Fin k → E4 => (∏ j, f' j (y j)) • (A k (fun j => V j.succ) (euclid y) : K.H) := by
    have ss : Function.support (fun y : Fin k → E4 => (∏ j, f' j (y j)) • (A k (fun j => V j.succ) (euclid y) : K.H)) ⊆
        Set.univ.pi fun j => tsupport (f' j) := fun y hy => by
      by_contra n; exact hy (by simp [p0 f' y n])
    rw [← integrableOn_iff_integrable_of_support_subset ss]
    exact ((cp f').continuousOn.smul ((pA.cont k _).comp euclid_continuous.continuousOn fun y hy =>
      euclid_memP (support_later pL hy))).integrableOn_compact (isCompact_univ_pi cf')
  have e1 : ⟪K.cls Fτ, (φ (V 0) h v : K.H)⟫_ℂ = ∫ y : Fin k → E4, (∏ j, f j (y j)) * ∫ x, h x * M x y := by
    haveI : (volume : Measure (Fin k → E4)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    rw [← es, ← et v, hv, av f' pL, ← integral_inner iA,
      ← integral_add_right_eq_self (fun y : Fin k → E4 => (∏ j, f j (y j)) * ∫ x, h x * M x y) y0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have pe : ∏ j, f j ((y + y0) j) = ∏ j, f' j (y j) := Finset.prod_congr rfl fun j _ => by simp [f', y0, sh_apply]
    simp only [inner_smul_right, pe]
    by_cases hy : y ∈ Set.univ.pi fun j => tsupport (f' j)
    · rw [val y hy]
    · rw [p0 f' y hy, zero_mul, zero_mul]
  -- Fubini
  let C : Set (E4 × (Fin k → E4)) := tsupport h ×ˢ Set.univ.pi fun j => tsupport (f j)
  have iM : Integrable (Function.uncurry fun (x : E4) (y : Fin k → E4) => h x * ((∏ j, f j (y j)) * M x y)) (volume.prod volume) := by
    have ss : Function.support (Function.uncurry fun (x : E4) (y : Fin k → E4) => h x * ((∏ j, f j (y j)) * M x y)) ⊆ C := fun p hp => by
      refine ⟨by_contra fun n => hp ?_, by_contra fun n => hp ?_⟩
      · simp [Function.uncurry, image_eq_zero_of_nmem_tsupport n]
      · simp [Function.uncurry, p0 f p.2 n]
    rw [← integrableOn_iff_integrable_of_support_subset ss]
    refine ContinuousOn.integrableOn_compact (ch.isCompact.prod (isCompact_univ_pi cf)) ?_
    refine (h.continuous.comp continuous_fst).continuousOn.mul (((cp f).comp continuous_snd).continuousOn.mul (continuousOn_const.inner ?_))
    refine (pA.cont (k + 1) V).comp (f := fun p : E4 × (Fin k → E4) => (Fin.cons (up τ p.1) (euclid p.2) : Fin (k + 1) → Fin 4 → ℂ))
      (Continuous.continuousOn ?_) fun p hp => ?_
    · refine continuous_pi fun j => Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]; unfold up; fun_prop
      · simp only [Fin.cons_succ]; exact (continuous_apply j).comp (euclid_continuous.comp continuous_snd)
    · have m : p.2 - y0 ∈ later k := support_later pL fun j _ => by
        have : p.2 j ∈ tsupport (f j) := hp.2 j trivial
        refine closure_minimal (s := Function.support (f j)) (t := (fun x => x - τ • e0) ⁻¹' tsupport (f' j)) (fun x hx => subset_tsupport _ ?_)
          ((isClosed_tsupport _).preimage (by fun_prop)) this
        simpa [f', sh_apply] using hx
      have := step_mem (euclid_memP m) p.1 t0
      rwa [upAll_euclid, show (p.2 - y0 + fun _ => τ • e0) = p.2 from sub_add_cancel _ _] at this
  rw [e1]
  have sw := integral_integral_swap iM
  simp only [integral_const_mul] at sw
  rw [sw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)

example (h : WordHeat) : NearReal := nearReal h

end Recon
