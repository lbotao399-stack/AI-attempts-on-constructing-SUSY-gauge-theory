import Mathlib

/-! # Multilinear maps and integrals, one variable at a time

`p` is a seminorm on `E` and `e : A → E` is continuous for `p`. If `f j = ∫ u j a • e a da` weakly for each `j`, then
`W f = ∫ (∏ u j (a j)) • W (e (a 1), …, e (a k)) da` for each multilinear map `W` that is bounded by the product of the seminorms. -/

noncomputable section

open scoped Topology
open MeasureTheory Filter

namespace SchwartzKernel

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (p : Seminorm ℂ E) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : Type*} [TopologicalSpace A] (e : A → E)

/-- A multilinear map bounded by the product of seminorms is continuous along a family that is continuous for the seminorm. -/
theorem multi_continuous (he : ∀ a₀, Tendsto (fun a => p (e a - e a₀)) (𝓝 a₀) (𝓝 0)) {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k => E) H)
    (C : ℝ) (hW : ∀ f, ‖W f‖ ≤ C * ∏ j, p (f j)) : Continuous fun a : Fin k → A => W fun j => e (a j) := by
  letI : SeminormedAddCommGroup E := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℂ E := { norm_smul_le := fun c x => (map_smul_eq_mul p c x).le }
  have hc : Continuous e := continuous_iff_continuousAt.mpr fun a₀ => tendsto_iff_norm_sub_tendsto_zero.mpr (he a₀)
  exact (MultilinearMap.continuous_of_bound W C hW).comp (continuous_pi fun j => hc.comp (continuous_apply j))

variable [MeasureSpace A] [BorelSpace A] [SecondCountableTopology A] [SigmaFinite (volume : Measure A)]

/-- `f = ∫ u a • e a da` for every linear map into `H` that is bounded by the seminorm. -/
structure Rep (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] (u : A → ℂ) (f : E) : Prop where
  cont : Continuous u
  int : Integrable fun a => ‖u a‖ * p (e a)
  eq : ∀ L : E →ₗ[ℂ] H, (∃ C, 0 ≤ C ∧ ∀ f, ‖L f‖ ≤ C * p f) → ∫ a, u a • L (e a) = L f

theorem multi_integrable (he : ∀ a₀, Tendsto (fun a => p (e a - e a₀)) (𝓝 a₀) (𝓝 0)) {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k => E) H)
    (C : ℝ) (hW : ∀ f, ‖W f‖ ≤ C * ∏ j, p (f j)) (u : Fin k → A → ℂ) (hu : ∀ j, Continuous (u j))
    (hi : ∀ j, Integrable fun a => ‖u j a‖ * p (e a)) : Integrable fun a : Fin k → A => (∏ j, u j (a j)) • W fun j => e (a j) := by
  haveI : SecondCountableTopologyEither (Fin k → A) H := secondCountableTopologyEither_of_left _ _
  have c : Continuous fun a : Fin k → A => (∏ j, u j (a j)) • W fun j => e (a j) :=
    (continuous_finset_prod _ fun j _ => (hu j).comp (continuous_apply j)).smul (multi_continuous p e he W C hW)
  refine ((Integrable.fintype_prod hi).const_mul C).mono' c.aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [norm_smul, norm_prod, Finset.prod_mul_distrib]
  calc _ ≤ (∏ j, ‖u j (a j)‖) * (C * ∏ j, p (e (a j))) := mul_le_mul_of_nonneg_left (hW _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by ring

theorem multi_integral [CompleteSpace H] (he : ∀ a₀, Tendsto (fun a => p (e a - e a₀)) (𝓝 a₀) (𝓝 0)) {k : ℕ} (W : MultilinearMap ℂ (fun _ : Fin k => E) H)
    (C : ℝ) (hC : 0 ≤ C) (hW : ∀ f, ‖W f‖ ≤ C * ∏ j, p (f j)) (u : Fin k → A → ℂ) (f : Fin k → E) (h : ∀ j, Rep p e H (u j) (f j)) :
    ∫ a : Fin k → A, (∏ j, u j (a j)) • W (fun j => e (a j)) = W f := by
  induction k generalizing C with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty, integral_dirac]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    exact congrArg W (Subsingleton.elim _ _)
  | succ k ih =>
    have int := multi_integrable p e he W C hW u (fun j => (h j).cont) fun j => (h j).int
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure A)) 0).symm
    rw [volume_pi, ← mp.integral_comp']
    rw [volume_pi, ← mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at int
    refine (integral_prod _ int).trans ?_
    simp only [Function.comp_apply]
    have cur (x : E) (f' : Fin k → E) : ‖W.curryLeft x f'‖ ≤ (C * p x) * ∏ j, p (f' j) := by
      rw [MultilinearMap.curryLeft_apply]
      refine (hW _).trans_eq ?_
      rw [Fin.prod_univ_succ, Fin.cons_zero, mul_assoc]; simp
    have inner (a₀ : A) : ∫ a' : Fin k → A, (∏ j, u j ((MeasurableEquiv.piFinSuccAbove (fun _ => A) 0).symm (a₀, a') j)) •
        W (fun j => e ((MeasurableEquiv.piFinSuccAbove (fun _ => A) 0).symm (a₀, a') j)) =
        u 0 a₀ • W.curryLeft (e a₀) (fun j => f j.succ) := by
      rw [← ih (W.curryLeft (e a₀)) (C * p (e a₀)) (mul_nonneg hC (apply_nonneg _ _)) (cur _) (fun j => u j.succ) (fun j => f j.succ)
        (fun j => h j.succ), ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun a' => ?_)
      have c : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) 0).symm (a₀, a')) = Fin.cons a₀ a' := by
        simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
      have c' : (fun j => e ((Fin.cons a₀ a' : Fin (k + 1) → A) j)) = Fin.cons (e a₀) fun j => e (a' j) := by
        ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      simp only [c, c', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_smul, MultilinearMap.curryLeft_apply]
    simp_rw [volume_pi] at inner
    simp_rw [inner]
    let L : E →ₗ[ℂ] H :=
      { toFun := fun x => W.curryLeft x fun j => f j.succ
        map_add' := fun x y => by rw [map_add, MultilinearMap.add_apply]
        map_smul' := fun c x => by rw [map_smul, MultilinearMap.smul_apply, RingHom.id_apply] }
    refine ((h 0).eq L ⟨C * ∏ j : Fin k, p (f j.succ), mul_nonneg hC (Finset.prod_nonneg fun _ _ => apply_nonneg _ _), fun x =>
      (cur x _).trans_eq (by ring)⟩).trans ?_
    change W (Fin.cons (f 0) fun j => f j.succ) = W f
    exact congrArg W (Fin.cons_self_tail f)

end SchwartzKernel
