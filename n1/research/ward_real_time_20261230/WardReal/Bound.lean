import WardReal.Jump

/-! # A uniform bound for the flux through the sides, and the charge profile -/

noncomputable section

open scoped Topology ContDiff SchwartzMap
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge
open RealFlux (X3 Pt e4 e4L e4_continuous e4_smooth r3 r3_add r3_nonneg r3_continuous r3_sq r3_zero test_smooth test_compact)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

theorem r3_dist (x y : X3) : r3 x - r3 y ≤ r3 (x - y) := by
  have := r3_add (x - y) y
  rw [sub_add_cancel] at this; linarith

theorem r3_ball (ρ : ℝ) : IsCompact {y : X3 | r3 y ≤ ρ} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le r3_continuous continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : X3)) (r := |ρ|)).subset fun y hy => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  have hy : r3 y ≤ ρ := hy
  have h0 := r3_nonneg y
  have h1 : y i ^ 2 ≤ r3 y ^ 2 := by
    rw [r3_sq]; exact Finset.single_le_sum (f := fun k => y k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  have := abs_le_abs_of_sq_le_sq h1
  rw [abs_of_nonneg h0] at this
  exact this.trans (hy.trans (le_abs_self ρ))
where
  abs_le_abs_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) : |a| ≤ |b| := sq_le_sq.1 h

variable {k m : ℕ} {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {La : Fin k → Label} {Lb : Fin m → Label} {P : Fin 4 → Label} {Q : Label} {s : ℂ}
  {R : ℝ} {a : Fin k → Fin 4 → ℂ} {b : Fin m → Fin 4 → ℂ} {A : Set X3} {χ : X3 → ℂ}

theorem sid_bound (ax : Axioms S G o) (B : Built S G o M) (st : ∀ μ, Statistics o Q (P μ) s) (hR : 0 < R) (fit : ∀ σ : ℝ, 0 ≤ σ → Fit R a (upAll σ b))
    (hχ : ContDiff ℝ ∞ χ) (hA : IsCompact A) {ρ τ r : ℝ} (hr : 2 * ρ + τ < r) (far : ∀ x ∈ A, r ≤ r3 x) :
    ∃ C : ℝ, ∀ (v ζ : ℂ) (y : X3) (σ : ℝ), |v.im| ≤ R / 2 → |ζ.im| ≤ R / 2 → |v.re| ≤ τ → |ζ.re| ≤ ρ → r3 y ≤ ρ → 0 ≤ σ → σ ≤ 1 →
      ‖sid (M.W _) La P Q Lb s a (upAll σ b) A χ v ζ y‖ ≤ C := by
  have cd : ∀ l : Fin 3, Continuous fun x => fderiv ℝ χ x (Pi.single l 1) := fun l => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  let D : Set (ℂ × ℂ × X3 × ℝ) := (Icc (-τ) τ ×ℂ Icc (-(R / 2)) (R / 2)) ×ˢ (Icc (-ρ) ρ ×ℂ Icc (-(R / 2)) (R / 2)) ×ˢ {y : X3 | r3 y ≤ ρ} ×ˢ Icc 0 1
  have cD : IsCompact D := (isCompact_Icc.reProdIm isCompact_Icc).prod ((isCompact_Icc.reProdIm isCompact_Icc).prod ((r3_ball ρ).prod isCompact_Icc))
  have cu : Continuous fun q : ℂ × ℂ × X3 × ℝ => upAll q.2.2.2 b := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    unfold upAll
    split_ifs <;> fun_prop
  have c : ContinuousOn (fun q : ℂ × ℂ × X3 × ℝ => sid (M.W _) La P Q Lb s a (upAll q.2.2.2 b) A χ q.1 q.2.1 q.2.2.1) D := by
    refine continuousOn_const.mul (continuousOn_finset_sum _ fun l _ => ?_)
    refine wt_cont ax B (st l.succ) hA (cd l) (Y := ℂ × ℂ × X3 × ℝ) (v := fun q => q.1) (ζ := fun q => q.2.1) (y := fun q => q.2.2.1)
      (c := fun q => upAll q.2.2.2 b) (by fun_prop) (by fun_prop) (by fun_prop) cu (fun q hq => fit _ hq.2.2.2.1) fun q hq x hx => ?_
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hq
    have h1 := abs_le.2 h1
    have h2 := abs_le.2 h2
    have h3 := abs_le.2 h3
    have h4 := abs_le.2 h4
    have h5 : r3 q.2.2.1 ≤ ρ := h5
    refine ⟨h2.trans_lt (by linarith), h4.trans_lt (by linarith), .inr ?_⟩
    have := abs_sub q.1.re q.2.1.re
    have := r3_dist x q.2.2.1
    have := far x hx
    show |q.1.re - q.2.1.re| < r3 (x - q.2.2.1)
    linarith
  obtain ⟨C, hC⟩ := cD.exists_bound_of_continuousOn c
  exact ⟨C, fun v ζ y σ h1 h2 h3 h4 h5 h6 h7 => hC (v, ζ, y, σ) ⟨⟨abs_le.1 h3, abs_le.1 h1⟩, ⟨abs_le.1 h4, abs_le.1 h2⟩, h5, h6, h7⟩⟩

/-- The two factors of a charge profile, as smooth functions. -/
theorem profile_split {τ r : ℝ} {f : Test} (hf : ChargeProfile τ r f) : ∃ (η : ℝ → ℂ) (χ : X3 → ℂ), (∀ p : Pt, f (e4 p) = η p.1 * χ p.2) ∧
    Continuous η ∧ (∀ t, τ < |t| → η t = 0) ∧ ∫ t, η t = 1 ∧ ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x, r3 x ≤ r → χ x = 1 := by
  obtain ⟨fc, η, χ, hη, sη, oη, hχ⟩ := hf
  have out : ∀ t, τ < |t| → η t = 0 := fun t ht => image_eq_zero_of_nmem_tsupport fun q => absurd (abs_le.2 (sη q)) (not_le.2 ht)
  have form : ∀ p : Pt, f (e4 p) = (η p.1 : ℂ) * (χ p.2 : ℂ) := fun p => by
    have := hη (e4 p); push_cast at this; exact this
  have χ0 : χ 0 = 1 := hχ 0 (by simp; positivity)
  have χ1 : ∀ x, r3 x ≤ r → χ x = 1 := fun x hx => hχ x (by rw [← r3_sq]; exact pow_le_pow_left₀ (r3_nonneg x) hx 2)
  obtain ⟨t₀, ht⟩ : ∃ t, η t ≠ 0 := by
    by_contra n
    push_neg at n
    simp [n] at oη
  have ht : (η t₀ : ℂ) ≠ 0 := by exact_mod_cast ht
  have eχ : (fun x : X3 => (χ x : ℂ)) = fun x => (η t₀ : ℂ)⁻¹ * f (e4 (t₀, x)) := by
    funext x; rw [form]; simp only; rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have eη : (fun t : ℝ => (η t : ℂ)) = fun t => f (e4 (t, 0)) := by
    funext t; rw [form]; simp only [χ0]; simp
  refine ⟨fun t => (η t : ℂ), fun x => (χ x : ℂ), form, ?_, fun t ht => by simp [out t ht], ?_, ?_, ?_, fun x hx => by simp [χ1 x hx]⟩
  · rw [eη]; exact (test_smooth f).continuous.comp (by fun_prop)
  · rw [integral_complex_ofReal, oη]; simp
  · rw [eχ]
    exact contDiff_const.mul ((test_smooth f).comp (contDiff_prodMk_right t₀))
  · rw [eχ]
    refine HasCompactSupport.mul_left (HasCompactSupport.intro ((test_compact fc).isCompact.image continuous_snd) fun x hx => ?_)
    exact image_eq_zero_of_nmem_tsupport (f := fun p => f (e4 p)) (x := ((t₀, x) : Pt)) fun h => hx ⟨_, h, rfl⟩

/-- The set where the space factor may change. -/
theorem profile_shell {r : ℝ} {χ : X3 → ℂ} (cχ : HasCompactSupport χ) (h1 : ∀ x, r3 x ≤ r → χ x = 1) :
    IsCompact (tsupport χ ∩ {x | r ≤ r3 x}) ∧ (∀ x, x ∉ tsupport χ ∩ {x | r ≤ r3 x} → fderiv ℝ χ x = 0) ∧ ∀ x, r3 x < r → ∀ᶠ z in 𝓝 x, χ z = 1 := by
  have near : ∀ x, r3 x < r → ∀ᶠ z in 𝓝 x, χ z = 1 := fun x hx => by
    filter_upwards [r3_continuous.continuousAt.eventually_lt continuousAt_const hx] with z hz using h1 z hz.le
  refine ⟨cχ.isCompact.inter_right (isClosed_le continuous_const r3_continuous), fun x hx => ?_, near⟩
  by_cases h : x ∈ tsupport χ
  · have lt : r3 x < r := not_le.1 fun q => hx ⟨h, q⟩
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := χ) (f := fun _ => 1) (near x lt)]; simp
  · exact image_eq_zero_of_nmem_tsupport (f := fderiv ℝ χ) fun q => h (tsupport_fderiv_subset ℝ q)

end WardReal
