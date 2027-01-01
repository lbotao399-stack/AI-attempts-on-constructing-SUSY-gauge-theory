import TargetReconstruction.Words.RebuildA

/-!
We prove that the rapidly decreasing coefficients yield a smooth integral of
product atoms. Fubini and the formula for the window transform identify the
resulting kernel with the given functional on tests in the smaller balls.
-/

namespace TargetReconstruction.Words
open MeasureTheory Filter Paper SchwartzKernel Rebuild
open scoped Topology ContDiff SchwartzMap
noncomputable section

namespace Rebuild

private theorem smooth_integral {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace A] [SecondCountableTopology A] [MeasureSpace A] [BorelSpace A]
    (E : A → 𝓢(V, ℂ)) (hE : Continuous E) (Φ : A → ℂ) (hΦ : Measurable Φ)
    (hi : ∀ m, Integrable fun a => sn m (Φ a • E a)) :
    ContDiff ℝ ∞ (fun x => ∫ a, (Φ a • E a) x) := by
  let G := fun a => Φ a • E a
  let H := fun x => ∫ a, G a x
  have hm (n : ℕ) (x : V) : AEStronglyMeasurable (fun a => (iteratedFDeriv ℝ n (G a) x : MM V n)) volume := by
    let L : 𝓢(V, ℂ) →L[ℂ] MM V n :=
      (ev n ⟨(0, n), Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, le_rfl⟩)⟩ x).comp (J n)
    have he (f : 𝓢(V, ℂ)) : L f = iteratedFDeriv ℝ n f x := by
      change (‖x‖ ^ 0 : ℝ) • (iteratedFDeriv ℝ n f x : MM V n) = _
      rw [pow_zero, one_smul]
    haveI : SecondCountableTopologyEither A (MM V n) := secondCountableTopologyEither_of_left A _
    simp_rw [← he, G, map_smul]
    exact hΦ.aestronglyMeasurable.smul (L.continuous.comp hE).aestronglyMeasurable
  have int (n : ℕ) (x : V) : Integrable (fun a => (iteratedFDeriv ℝ n (G a) x : MM V n)) :=
    (hi n).mono' (hm n x) (Eventually.of_forall fun a => norm_iteratedFDeriv_le_sn le_rfl _ x)
  have step (n : ℕ) (x : V) :
      HasFDerivAt (fun y => ∫ a, iteratedFDeriv ℝ n (G a) y)
        (∫ a, fderiv ℝ (iteratedFDeriv ℝ n (G a)) x) x := by
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ
    have s' (h : 𝓢(V, ℂ)) (x : V) : fderiv ℝ (iteratedFDeriv ℝ n h) x = e (iteratedFDeriv ℝ (n + 1) h x) := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact (e.apply_symm_apply _).symm
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume) (x₀ := x)
      (F := fun x a => iteratedFDeriv ℝ n (G a) x) (F' := fun x a => fderiv ℝ (iteratedFDeriv ℝ n (G a)) x)
      (bound := fun a => sn (n + 1) (G a)) univ_mem (Eventually.of_forall fun x => hm n x) (int n x)
      (by simp_rw [s']; exact e.continuous.comp_aestronglyMeasurable (hm (n + 1) x))
      (Eventually.of_forall fun a y _ => by
        show ‖fderiv ℝ (iteratedFDeriv ℝ n (G a)) y‖ ≤ sn (n + 1) (G a)
        rw [s', LinearIsometryEquiv.norm_map]; exact norm_iteratedFDeriv_le_sn le_rfl _ y)
      (hi (n + 1))
      (Eventually.of_forall fun a y _ =>
        (((G a).smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top n) y).hasFDerivAt)
  have eq (n : ℕ) : iteratedFDeriv ℝ n H = fun x => ∫ a, iteratedFDeriv ℝ n (G a) x := by
    funext x
    induction n generalizing x with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, H]
      exact ((continuousMultilinearCurryFin0 ℝ V ℂ).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
    | succ n ih =>
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) ℂ
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [funext ih, (step n x).fderiv]
      exact (e.symm.toLinearIsometry.integral_comp_comm _).symm
  change ContDiff ℝ ∞ H
  refine contDiff_of_differentiable_iteratedFDeriv fun n _ => ?_
  rw [eq n]
  exact fun x => (step n x).differentiableAt

variable {k : ℕ}

private def reverseFreq (p : Phase k) : Pts Space k × Pts Space k :=
  ((join p).1, -(join p).2)

private theorem continuous_reverseFreq : Continuous (reverseFreq (k := k)) :=
  continuous_join.fst.prodMk continuous_join.snd.neg

private theorem integrable_family (v : 𝓢(Pts Space k, ℂ)) (hc : HasCompactSupport v)
    (Φ : Phase k → ℂ) (hΦ : Measurable Φ)
    (hd : ∀ N : ℕ, ∃ C : ℝ, ∀ p, wt (join p) ^ N * ‖Φ p‖ ≤ C)
    (m : ℕ) : Integrable fun p => sn m (Φ p • atom v (reverseFreq p)) := by
  have iw : Integrable fun p : Phase k => ∏ j, (wt (p j) ^ dm Space)⁻¹ :=
    Integrable.fintype_prod fun _ => integrable_wt
  obtain ⟨C, hC, ha⟩ := atom_bound v m
  obtain ⟨D, hD⟩ := hd (m + dm Space * k)
  refine (iw.const_mul (C * D)).mono' ?_ (Eventually.of_forall fun p => ?_)
  · simp_rw [map_smul_eq_mul]
    exact (hΦ.norm.mul ((continuous_sn m).comp
      ((continuous_atom v hc).comp continuous_reverseFreq)).measurable).aestronglyMeasurable
  · have hpos : 0 < ∏ j, wt (p j) ^ dm Space := Finset.prod_pos fun j _ => pow_pos (wt_pos _) _
    have hp : (∏ j, wt (p j) ^ dm Space) ≤ wt (join p) ^ (dm Space * k) := by
      calc _ ≤ ∏ _j : Fin k, wt (join p) ^ dm Space :=
              Finset.prod_le_prod (fun _ _ => pow_nonneg (wt_pos _).le _) fun j _ =>
                pow_le_pow_left₀ (wt_pos _).le (wt_le_join p j) _
           _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    have hw : wt (reverseFreq p) = wt (join p) := by simp [wt, reverseFreq]
    rw [Real.norm_of_nonneg (sn_nonneg _ _), map_smul_eq_mul, Finset.prod_inv_distrib,
        ← div_eq_mul_inv, le_div_iff₀ hpos]
    have h := ha (reverseFreq p)
    rw [hw] at h
    calc
      _ ≤ (‖Φ p‖ * (C * wt (join p) ^ m)) * wt (join p) ^ (dm Space * k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h (norm_nonneg _)) hp hpos.le
          (mul_nonneg (norm_nonneg _) ((sn_nonneg _ _).trans h))
      _ = C * (wt (join p) ^ (m + dm Space * k) * ‖Φ p‖) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hD p) hC

private def valueAt (v : 𝓢(Pts Space k, ℂ)) (Φ : Phase k → ℂ) (p : Phase k)
    (x : Fin k → Space) : ℂ :=
  (Φ p • atom v (reverseFreq p)) ((ee Space k).symm x)

set_option maxHeartbeats 800000 in
private theorem swap (v : 𝓢(Pts Space k, ℂ)) (Φ : Phase k → ℂ) (hΦ : Measurable Φ)
    (hi : Integrable fun p => sn 0 (Φ p • atom v (reverseFreq p))) (g : Fin k → Test) :
    (∫ p, ∫ x, (∏ j, g j (x j)) * valueAt v Φ p x) =
      ∫ x, (∏ j, g j (x j)) * ∫ p, valueAt v Φ p x := by
  let f (x : Fin k → Space) := ∏ j, g j (x j)
  have cf : Continuous f := continuous_finsetProd _ fun j _ => (g j).continuous.comp (continuous_apply j)
  have int : Integrable f := Integrable.fintype_prod fun j => (g j).integrable
  have c : Continuous fun z : Phase k × (Fin k → Space) =>
      atom v (reverseFreq z.1) ((ee Space k).symm z.2) :=
    (contDiff_atom_uncurried v).continuous.comp
      ((continuous_reverseFreq.comp continuous_fst).prodMk ((ee Space k).symm.continuous.comp continuous_snd))
  have h : Integrable (Function.uncurry fun p x => f x * valueAt v Φ p x) (volume.prod volume) := by
    refine (hi.mul_prod int.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((cf.comp continuous_snd).measurable.mul
        ((hΦ.comp measurable_fst).mul c.measurable)).aestronglyMeasurable
    · simp only [Function.uncurry, valueAt, norm_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_le_sn 0 _ _) (norm_nonneg _)
  letI : SigmaFinite (volume : Measure (Phase k)) :=
    Measure.pi.sigmaFinite (fun _ : Fin k => (volume : Measure (Space × Space)))
  refine (integral_integral_swap (μ := (volume : Measure (Phase k)))
    (ν := (volume : Measure (Fin k → Space))) (f := fun p x => f x * valueAt v Φ p x) h).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x => integral_const_mul _ _)

private theorem transform (w : Test) (hc : HasCompactSupport w) (Φ : Phase k → ℂ)
    (g : Fin k → Test) (p : Phase k) :
    (∏ j, amb w (g j) (p j)) * Φ p =
      ∫ x, (∏ j, g j (x j)) * valueAt (win w hc k) Φ p x := by
  simp_rw [amb_eq]
  rw [← integral_fintype_prod_volume_eq_prod
    (fun j (x : Space) => g j x * w (x - (p j).1) * wave (-(p j).2) x), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [valueAt, _root_.smul_apply, smul_eq_mul, atom_win]
  simp only [reverseFreq, join_fst,
    PiLp.neg_apply, join_snd, atom_apply, Finset.prod_mul_distrib]
  change ((∏ j, g j (x j)) * (∏ j, w (x j - (p j).1)) * (∏ j, wave (-(p j).2) (x j))) * Φ p =
    (∏ j, g j (x j)) * (Φ p * ((∏ j, w (x j - (p j).1)) * (∏ j, wave (-(p j).2) (x j))))
  ring

end Rebuild

theorem rebuildNode : RebuildNode := by
  intro k y ρ r L hρ hL hd
  obtain ⟨w, hc, hw, h1⟩ := window hρ
  obtain ⟨Φ, hΦ, decay, rep⟩ := amplitude y hρ r L hL w hc hw h1
    (hd w (hw.trans (Metric.closedBall_subset_closedBall (by linarith))))
  let v := win w hc k
  have hv : HasCompactSupport v := win_compact w hc
  have hi := integrable_family v hv Φ hΦ decay
  refine ⟨fun x => ∫ p, valueAt v Φ p x, ?_, fun g hg => ?_⟩
  · have h := smooth_integral (fun p : Phase k => atom v (reverseFreq p))
      ((continuous_atom v hv).comp continuous_reverseFreq) Φ hΦ hi
    exact (h.comp (ee Space k).symm.contDiff).contDiffOn
  · rw [rep g hg, ← swap v Φ hΦ (hi 0) g]
    exact integral_congr_ae (Eventually.of_forall (transform w hc Φ g))

end
end TargetReconstruction.Words
