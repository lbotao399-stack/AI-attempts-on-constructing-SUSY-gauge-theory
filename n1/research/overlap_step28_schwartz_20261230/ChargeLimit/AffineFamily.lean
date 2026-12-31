import ChargeLimit.TailFamily

/-! Pullback by a continuous family of invertible affine maps is continuous
as a Schwartz-valued function. The parameter space need not be smooth. -/
noncomputable section
open Filter SchwartzKernel
open scoped ContDiff Topology
namespace ChargeLimit

abbrev Transform := X →L[ℝ] X

lemma affine_bound (a : X) (M N : Transform) (h : ∀ x, N (M x) = x)
    (f g : Test) (he : ∀ x, g x = f (M (x-a))) (k n : ℕ) (x : X) :
    ‖x‖^k * ‖jetAt n g x‖ ≤ ((‖N‖+‖a‖)^k * ‖M‖^n) *
      (2 ^ (max k n) * sn (max k n) f) := by
  let y := M (x-a)
  have hy : ‖x‖ ≤ (‖N‖+‖a‖) * (1+‖y‖) := by
    calc
      _ = ‖N y + a‖ := by rw [show N y = x-a from h _,sub_add_cancel]
      _ ≤ ‖N‖ * ‖y‖ + ‖a‖ := (norm_add_le _ _).trans (add_le_add_left (N.le_opNorm y) _)
      _ ≤ _ := by nlinarith [norm_nonneg N,mul_nonneg (norm_nonneg a) (norm_nonneg y)]
  have hg : ‖jetAt n g x‖ ≤ ‖jetAt n f y‖ * ‖M‖^n := by
    have he' : ⇑g = fun z => (⇑f ∘ M) (z-a) := funext he
    unfold jetAt
    rw [he',iteratedFDeriv_comp_sub,M.iteratedFDeriv_comp_right (f.smooth ⊤) (x-a)
      (by exact_mod_cast le_top)]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,y] using
      (iteratedFDeriv ℝ n f y).norm_compContinuousLinearMap_le (fun _ => M)
  calc
    _ ≤ ((‖N‖+‖a‖) * (1+‖y‖))^k * (‖jetAt n f y‖ * ‖M‖^n) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _) hg (norm_nonneg _) (by positivity)
    _ = ((‖N‖+‖a‖)^k * ‖M‖^n) * ((1+‖y‖)^k * ‖jetAt n f y‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_sn (le_max_left k n) (le_max_right k n) f y)
      (by positivity)

theorem affine_continuous {A : Type*} [TopologicalSpace A] (a : A → X) (M N : A → Transform)
    (ha : Continuous a) (hM : Continuous M) (hN : Continuous N)
    (h : ∀ p x, N p (M p x) = x) (f : Test) (G : A → Test)
    (he : ∀ p x, G p x = f (M p (x-a p))) : Continuous G := by
  apply continuous_decay G
  · intro n
    let Γ : (X × Transform) × X → ℂ := fun z => f (z.1.2 (z.2 - z.1.1))
    have hΓ : ContDiff ℝ ∞ Γ :=
      (f.smooth ⊤).comp ((contDiff_snd.comp contDiff_fst).clm_apply
        (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
    have ce := (slice_continuous Γ hΓ n).comp
      (((ha.prodMk hM).comp continuous_fst).prodMk (continuous_snd (X:=A) (Y:=X)))
    have eg (p : A) : ⇑(G p) = fun x => Γ ((a p,M p),x) := funext (he p)
    simp_rw [jetAt,eg]
    exact ce
  · intro p k n
    let B := fun p => ((‖N p‖+‖a p‖)^k * ‖M p‖^n) * (2^(max k n) * sn (max k n) f)
    have hc : Continuous B :=
      (((hN.norm.add ha.norm).pow _).mul (hM.norm.pow _)).mul continuous_const
    refine ⟨B p + 1,?_⟩
    filter_upwards [(hc.tendsto p).eventually (gt_mem_nhds (show B p < B p + 1 by linarith))]
      with q hq
    exact fun x => (affine_bound (a q) (M q) (N q) (h q) f (G q) (he q) k n x).trans
      (show B q < B p + 1 from hq).le

end ChargeLimit
