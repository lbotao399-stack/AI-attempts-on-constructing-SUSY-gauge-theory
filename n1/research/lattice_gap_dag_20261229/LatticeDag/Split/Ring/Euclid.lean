import LatticeDag.Root

/-!
# Euclidean points determine the vacuum expectation values

* `tube_of_euclid`: a function that is holomorphic in the tube and vanishes at Euclidean points in the order of time is zero.
* `zero_of_smeared`: a continuous function whose integrals against separated test functions vanish is zero.
-/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology ContDiff
open MeasureTheory Filter Complex Set GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi

namespace LatticeDag.RingSplit

variable {k : ℕ}

theorem tube_order {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) : ∀ i j : Fin k, i < j → (z i 0).im < (z j 0).im := by
  cases k with
  | zero => exact fun i => i.elim0
  | succ k =>
    have : StrictMono fun i : Fin (k + 1) => (z i 0).im := Fin.strictMono_iff_lt_succ.2 fun i => by
      have := (hz i.castSucc i.succ (by simp)).1
      rw [sub_im] at this; linarith
    exact fun i j h => this h

theorem tube_of_euclid {D : (Fin k → Fin 4 → ℂ) → ℂ} (hD : DifferentiableOn ℂ D (tube k))
    (h0 : ∀ x : Fin k → E4, (∀ i j, i < j → x i 0 < x j 0) → D (euclid x) = 0) : EqOn D 0 (tube k) := by
  intro z hz
  let u : Fin k → Fin 4 → ℂ := fun j μ => if μ = 0 then ((z j 0).im : ℂ) * I else ((z j μ).re : ℂ)
  let v : Fin k → Fin 4 → ℂ := fun j μ => if μ = 0 then -((z j 0).re : ℂ) * I else ((z j μ).im : ℂ)
  let l : ℂ → Fin k → Fin 4 → ℂ := fun w => u + w • v
  have lI : l I = z := by
    funext j μ
    simp only [l, u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      conv_rhs => rw [← re_add_im (z j 0)]
      linear_combination (-((z j 0).re : ℂ)) * I_mul_I
    · conv_rhs => rw [← re_add_im (z j μ)]
      ring
  have l0 : l 0 = u := by simp [l]
  have hu : u ∈ tube k := by
    intro i j h
    have a := (hz i j h).1
    have e0 : (u j 0 - u i 0).im = (z j 0 - z i 0).im := by simp [u]
    have e (s : Fin 3) : (u j s.succ - u i s.succ).im = 0 := by simp [u, Fin.succ_ne_zero]
    rw [e0]; simp only [e]
    exact ⟨a, by simpa using pow_pos a 2⟩
  have ld : Differentiable ℂ l := (differentiable_const _).add (differentiable_id.smul_const v)
  set U : Set ℂ := l ⁻¹' tube k
  have Uo : IsOpen U := tube_open.preimage ld.continuous
  have Uc : Convex ℝ U := by
    intro p hp q hq a b ha hb hab
    have e : l (a • p + b • q) = a • l p + b • l q := by
      have : u = a • u + b • u := by rw [← add_smul, hab, one_smul]
      funext j μ
      have := congrFun (congrFun this j) μ
      simp only [l, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at this ⊢
      linear_combination this
    change l _ ∈ tube k
    rw [e]
    exact tube_convex hp hq ha hb hab
  have m0 : (0 : ℂ) ∈ U := by change l 0 ∈ tube k; rw [l0]; exact hu
  have mI : I ∈ U := by change l I ∈ tube k; rw [lI]; exact hz
  have an : DifferentiableOn ℂ (D ∘ l) U := hD.comp ld.differentiableOn fun w hw => hw
  have t0 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have t : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨t0, Eventually.of_forall fun n h => ?_⟩
    have k : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact k.ne' (Complex.ofReal_eq_zero.mp h)
  have real (r : ℝ) (hr : (r : ℂ) ∈ U) : (D ∘ l) r = 0 := by
    let x : Fin k → E4 := fun j => (WithLp.equiv 2 (Fin 4 → ℝ)).symm fun μ =>
      if μ = 0 then (z j 0).im - r * (z j 0).re else (z j μ).re + r * (z j μ).im
    have e : l r = euclid x := by
      funext j μ
      simp only [l, u, v, x, euclid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, WithLp.equiv_symm_pi_apply]
      by_cases h : μ = 0
      · simp only [h, if_true]; push_cast; ring
      · simp only [h, if_false]; push_cast; ring
    have o := tube_order (show l r ∈ tube k from hr)
    rw [comp_apply, e]
    refine h0 x fun i j h => ?_
    have := o i j h
    rw [e] at this
    simpa [euclid] using this
  have := (an.analyticOnNhd Uo).eqOn_zero_of_preconnected_of_frequently_eq_zero Uc.isPreconnected m0
    (t.frequently ((t0.eventually (Uo.mem_nhds m0)).mono fun n h => real _ h).frequently) mI
  simpa [lI] using this

/-- A function that is continuous at different points and has the integral zero against all separated products is zero there. -/
theorem zero_of_smeared {g : (Fin k → E4) → ℂ} (hg : ContinuousOn g {x | Injective x})
    (h : ∀ f : Fin k → Test, Sp f → ∫ x : Fin k → E4, g x * ∏ j, f j (x j) = 0) {x₀ : Fin k → E4} (hx : Injective x₀) : g x₀ = 0 := by
  by_contra ne
  have ca : ContinuousAt g x₀ := hg.continuousAt ((injective_open k).mem_nhds hx)
  have ev : ∀ᶠ x in 𝓝 x₀, Injective x ∧ ‖g x - g x₀‖ < ‖g x₀‖ / 2 :=
    (show ∀ᶠ x in 𝓝 x₀, Injective x from (injective_open k).mem_nhds hx).and
      (((ca.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using ne)))
  obtain ⟨ε, hε, ball⟩ := Metric.eventually_nhds_iff.1 ev
  have cl : ∀ x : Fin k → E4, (∀ j, dist (x j) (x₀ j) ≤ ε / 2) → Injective x ∧ ‖g x - g x₀‖ < ‖g x₀‖ / 2 :=
    fun x hx => ball ((dist_pi_le_iff (by positivity)).2 hx |>.trans_lt (by linarith))
  let b (j : Fin k) : ContDiffBump (x₀ j) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have cs (j) : HasCompactSupport fun x => ((b j).normed volume x : ℂ) :=
    (b j).hasCompactSupport_normed.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  let f (j : Fin k) : Test := (cs j).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (b j).contDiff_normed)
  have fe (j x) : f j x = ((b j).normed volume x : ℂ) := rfl
  have fs (j) : tsupport (f j) ⊆ Metric.closedBall (x₀ j) (ε / 2) := by
    have : tsupport (f j) ⊆ tsupport ((b j).normed volume) := closure_mono fun x hx => by
      intro q; exact hx (by rw [fe, q, ofReal_zero])
    rwa [(b j).tsupport_normed_eq] at this
  have sf : Sp f := by
    refine ⟨cs, fun i j n => Set.disjoint_left.2 fun y hi hj => ?_⟩
    have := (cl (update (update x₀ i y) j y) fun a => ?_).1
    · refine n (this ?_); rw [update_of_ne n, update_self, update_self]
    · by_cases q : a = j
      · subst q; rw [update_self]; exact fs a hj
      · rw [update_of_ne q]
        by_cases q' : a = i
        · subst q'; rw [update_self]; exact fs a hi
        · rw [update_of_ne q', dist_self]; positivity
  have z := h f sf
  let p : (Fin k → E4) → ℝ := fun x => ∏ j, (b j).normed volume (x j)
  have pe (x : Fin k → E4) : ∏ j, f j (x j) = (p x : ℂ) := by simp only [fe, p, ofReal_prod]
  have p0 (x) : 0 ≤ p x := Finset.prod_nonneg fun j _ => (b j).nonneg_normed _
  have p1 : ∫ x, p x = 1 := by
    rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_one fun j _ => (b j).integral_normed
  have pc : Continuous fun x : Fin k → E4 => ∏ j, f j (x j) := (prod_smooth f).continuous
  have pi' : Integrable fun x : Fin k → E4 => ∏ j, f j (x j) :=
    pc.integrable_of_hasCompactSupport (HasCompactSupport.intro (box_compact sf) fun x hx => prod_out hx)
  have ip : Integrable p := by
    have := pi'.re
    refine this.congr (Eventually.of_forall fun x => ?_)
    beta_reduce; rw [pe]; exact ofReal_re _
  have gi : Integrable fun x : Fin k → E4 => g x * ∏ j, f j (x j) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := box f) fun x hx => ?_).mp ?_
    · by_contra n
      exact hx (by beta_reduce; rw [prod_out n, mul_zero])
    · exact ContinuousOn.integrableOn_compact (box_compact sf) ((hg.mono (box_inj sf)).mul pc.continuousOn)
  have d : g x₀ = -∫ x : Fin k → E4, (g x - g x₀) * ∏ j, f j (x j) := by
    simp only [sub_mul]
    rw [integral_sub gi (pi'.const_mul _), z, integral_const_mul]
    simp only [pe]
    rw [show ∫ x, (p x : ℂ) = ((∫ x, p x : ℝ) : ℂ) from integral_ofReal, p1]; simp
  have bd : ‖g x₀‖ ≤ ‖g x₀‖ / 2 := by
    conv_lhs => rw [d, norm_neg]
    calc _ ≤ ∫ x, ‖g x₀‖ / 2 * p x := by
          refine norm_integral_le_of_norm_le (ip.const_mul _) (Eventually.of_forall fun x => ?_)
          rw [norm_mul, pe, norm_real, Real.norm_of_nonneg (p0 x)]
          by_cases m : x ∈ box f
          · exact mul_le_mul_of_nonneg_right (cl x fun j => fs j (m j trivial)).2.le (p0 x)
          · have : p x = 0 := by have := pe x; rw [prod_out m] at this; exact_mod_cast this.symm
            rw [this]; simp
      _ = _ := by rw [integral_const_mul, p1, mul_one]
  have : 0 < ‖g x₀‖ := norm_pos_iff.2 ne
  linarith

/-- Two continuations that agree at Euclidean points have the same boundary value. -/
theorem vev_eq {T : Theory} {V V' : Fin k → T.L} {F F' : (Fin k → Fin 4 → ℂ) → ℂ} (hF : Continues T V F) (hF' : Continues T V' F')
    (h : ∀ x : Fin k → E4, (∀ i j, i < j → x i 0 < x j 0) → F (euclid x) = F' (euclid x)) (f : Fin k → Test)
    (hf : ∀ j, HasCompactSupport (f j)) :
    vev T (List.ofFn fun j => (V j, f j)) = vev T (List.ofFn fun j => (V' j, f j)) := by
  have e := tube_of_euclid (D := fun z => F z - F' z) (hF.1.sub hF'.1) fun x hx => sub_eq_zero.2 (h x hx)
  have c : Continues T V F' := by
    refine ⟨hF'.1, fun f hf => (hF.2 f hf).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine integral_congr_ae (Eventually.of_forall fun x => congrArg (· * _) ?_)
    refine sub_eq_zero.1 (e (x := fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) ?_)
    have := pt_mem x (w := ε * I) (by simpa [upper] using hε)
    convert this using 3 with j μ
    by_cases h : μ = 0
    · simp [pt, h]; ring
    · simp [pt, h]
  have := tendsto_nhds_unique (c.2 f hf) (hF'.2 f hf)
  simpa only [vev, List.map_ofFn, Function.comp_def] using this

end LatticeDag.RingSplit
