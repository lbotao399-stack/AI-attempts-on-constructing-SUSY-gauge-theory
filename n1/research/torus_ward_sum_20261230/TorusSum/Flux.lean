import TorusSum.Words

/-! # A conserved current has no flux through the torus

`flux_total`: if `F` is one on all fields after summing over periods, and its derivatives vanish near the fields, then
`Σ_μ ν (J_μ(∂_μ F) l) = 0`. Reason: with a partition of unity `χ` on the torus put `H = χ (1 - Σ_k F(· + k d))`. The current smeared with `∂H` gives
zero by conservation. The sum of `F + H` over periods is one, so its derivatives have sum zero, and they give zero too (`wrap_zero`). -/

noncomputable section

open scoped SchwartzMap Topology ContDiff
open Filter SchwartzKernel
open GoT (Test Theory)
open LatticeGap.Xi (Word tests partialT SepP Rules Periodic varied)

namespace TorusSum

variable {T : Theory} {d : ℝ} {ν : Word T.L → ℂ}

theorem sep_sub {f g : Test} {l : List Test} (h : SepP d (f :: l)) (s : tsupport g ⊆ tsupport f) : SepP d (g :: l) := by
  obtain ⟨⟨a, b, c⟩, e⟩ := sep_cons.1 h
  exact sep_cons.2 ⟨⟨a.isCompact.of_isClosed_subset (isClosed_tsupport _) s, s.trans b, fun u hu => (c u hu).mono s subset_rfl⟩, e⟩

/-- The product of two tests. -/
def prod (F G : Test) (hF : HasCompactSupport F) : Test := ofCompact (fun x => F x * G x) ((F.smooth ⊤).mul (G.smooth ⊤)) hF.mul_right

theorem prod_left (F G : Test) (hF : HasCompactSupport F) : tsupport (prod F G hF) ⊆ tsupport F :=
  closure_mono fun _ hx => left_ne_zero_of_mul hx

theorem prod_right (F G : Test) (hF : HasCompactSupport F) : tsupport (prod F G hF) ⊆ tsupport G :=
  closure_mono fun _ hx => right_ne_zero_of_mul hx

theorem tsupport_tr_sub (G : Test) (v : E) : tsupport (tr G v) ⊆ {x | x - v ∈ tsupport G} := by
  refine closure_minimal (fun x hx => subset_tsupport _ ?_) ((isClosed_tsupport G).preimage (by fun_prop : Continuous fun x : E => x - v))
  rw [Function.mem_support, tr_apply] at hx
  exact hx

theorem sum_apply {ι : Type*} (s : Finset ι) (F : ι → Test) (x : E) : (∑ i ∈ s, F i : Test) x = ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, SchwartzMap.add_apply, ih]

theorem sum_neg_box (f : (Fin 4 → ℤ) → ℂ) : ∑ k ∈ box, f (-k) = ∑ k ∈ box, f k :=
  Finset.sum_equiv (Equiv.neg _) (fun k => ⟨neg_mem_box, fun h => by simpa using neg_mem_box h⟩) fun _ _ => rfl

/-- A test function whose sum over periods is zero gives zero. -/
theorem wrap_zero (hd : 0 < d) (R : Rules T (SepP d) ν) (P : Periodic T d ν) {l : Word T.L} {V : T.L} {G : Test}
    (h : SepP d (G :: tests l)) (w : ∀ x ∈ cube d, wrap d G x = 0) : ν ((V, G) :: l) = 0 := by
  obtain ⟨χ, cχ, sχ, one⟩ := exists_partition hd
  obtain ⟨⟨cG, sG, aG⟩, hl⟩ := sep_cons.1 h
  let A : (Fin 4 → ℤ) → Test := fun k => prod G (tr χ (-per d k)) cG
  let B : (Fin 4 → ℤ) → Test := fun k => prod χ (tr G (per d k)) cχ
  have hA (k) : SepP d (A k :: tests l) := sep_sub h (prod_left _ _ _)
  have hB (k) : SepP d (B k :: tests l) := by
    refine sep_cons.2 ⟨⟨cχ.mul_right, (prod_left _ _ _).trans sχ, fun g hg x hx y hy m e => ?_⟩, hl⟩
    refine aG g hg _ (tsupport_tr_sub G _ (prod_right _ _ _ hx)) y hy (m - k) ?_
    rw [e, sub_eq_add_neg m k, per_add, per_neg]; abel
  have AB (k) : ν ((V, B k) :: l) = ν ((V, A k) :: l) := by
    refine P [] l V (A k) (B k) k (per d k) (fun μ => rfl) (fun x => ?_) (hA k) (hB k)
    change χ (x + per d k) * tr G (per d k) (x + per d k) = G x * tr χ (-per d k) x
    rw [tr_apply, tr_apply, add_sub_cancel_right, sub_neg_eq_add, mul_comm]
  have eA : ∑ k ∈ box, A k = G := by
    ext x
    rw [sum_apply]
    change ∑ k ∈ box, G x * tr χ (-per d k) x = G x
    by_cases hx : x ∈ cube d
    · rw [← Finset.mul_sum, Finset.sum_congr rfl fun k _ => by rw [tr_apply, sub_neg_eq_add], one x hx, mul_one]
    · rw [apply_eq_zero sG hx]; simp
  have eB : ∑ k ∈ box, B k = 0 := by
    ext x
    rw [sum_apply]
    change ∑ k ∈ box, χ x * tr G (per d k) x = 0
    by_cases hx : x ∈ cube d
    · rw [← Finset.mul_sum, ← sum_neg_box, Finset.sum_congr rfl fun k _ => by rw [tr_apply, per_neg, sub_neg_eq_add]]
      rw [show ∑ k ∈ box, G (x + per d k) = 0 from w x hx, mul_zero]
    · rw [apply_eq_zero sχ hx]; simp
  rw [← eA, test_sum R box A V hl fun k _ => hA k, ← Finset.sum_congr rfl fun k _ => AB k, ← test_sum R box B V hl fun k _ => hB k, eB]
  exact test_zero R hl

theorem partial_sub (μ : Fin 4) (f : Test) : tsupport (partialT μ f) ⊆ tsupport f := tsupport_pderiv f _

/-- Conservation. -/
theorem flux_zero (R : Rules T (SepP d) ν) {J : Fin 4 → T.L} (cJ : ∑ μ, T.der μ (J μ) = 0) {l : Word T.L} {H : Test}
    (h : SepP d (H :: tests l)) : ∑ μ, ν ((J μ, partialT μ H) :: l) = 0 := by
  have e (μ : Fin 4) : ν ((J μ, partialT μ H) :: l) = -ν ((T.der μ (J μ), H) :: l) := by
    have := R.der [] l (J μ) μ H h
    rw [List.nil_append, List.nil_append] at this
    rw [this, neg_neg]
  rw [Finset.sum_congr rfl fun μ _ => e μ, Finset.sum_neg_distrib, ← label_sum R _ _ h, cJ, neg_eq_zero]
  exact label_zero R (a := []) h

/-- **No total flux.** -/
theorem flux_total (hd : 0 < d) (R : Rules T (SepP d) ν) (P : Periodic T d ν) {J : Fin 4 → T.L} (cJ : ∑ μ, T.der μ (J μ) = 0)
    {l : Word T.L} (hl : SepP d (tests l)) {F : Test} (sF : tsupport F ⊆ cube d) (dF : ∀ μ, SepP d (partialT μ F :: tests l))
    (one : ∀ g ∈ tests l, ∀ y ∈ tsupport g, ∀ᶠ z in 𝓝 y, wrap d F z = 1) : ∑ μ, ν ((J μ, partialT μ F) :: l) = 0 := by
  obtain ⟨χ, cχ, sχ, pχ⟩ := exists_partition hd
  let H : Test := ofCompact (fun x => χ x * (1 - wrap d F x)) ((χ.smooth ⊤).mul (contDiff_const.sub (contDiff_wrap F))) cχ.mul_right
  have Hχ : tsupport H ⊆ tsupport χ := closure_mono fun _ hx => left_ne_zero_of_mul hx
  have hH : SepP d (H :: tests l) := by
    refine sep_cons.2 ⟨⟨cχ.mul_right, Hχ.trans sχ, fun g hg x hx y hy k e => ?_⟩, hl⟩
    refine not_mem_tsupport_iff_eventuallyEq.2 ?_ hx
    have yc : y ∈ cube d := (hl.1 g hg).2 hy
    have c := (by fun_prop : Continuous fun z : E => z - per d k).tendsto' x y (by rw [e, add_sub_cancel_right])
    have m1 := c.eventually (one g hg y hy)
    have m2 := c.eventually ((isOpen_cube d).mem_nhds yc)
    filter_upwards [m1, m2] with z z1 z2
    change χ z * (1 - wrap d F z) = 0
    by_cases hz : z ∈ cube d
    · have := wrap_periodic hd sF (k := k) z2 (by rwa [sub_add_cancel])
      rw [sub_add_cancel, z1] at this
      rw [this, sub_self, mul_zero]
    · rw [apply_eq_zero sχ hz, zero_mul]
  have total : ∀ x ∈ cube d, wrap d (F + H) x = 1 := fun x hx => by
    have t : ∀ k ∈ box, H (x + per d k) = χ (x + per d k) * (1 - wrap d F x) := fun k _ => by
      change χ (x + per d k) * (1 - wrap d F (x + per d k)) = _
      by_cases hk : x + per d k ∈ cube d
      · rw [wrap_periodic hd sF hx hk]
      · rw [apply_eq_zero sχ hk, zero_mul, zero_mul]
    rw [wrap_add]
    conv_lhs => rw [show wrap d H x = ∑ k ∈ box, H (x + per d k) from rfl, Finset.sum_congr rfl t, ← Finset.sum_mul, pχ x hx]
    ring
  have z (μ : Fin 4) : ν ((J μ, partialT μ F) :: l) + ν ((J μ, partialT μ H) :: l) = 0 := by
    have dH : SepP d (partialT μ H :: tests l) := sep_sub hH (partial_sub μ H)
    have t := R.test [] l (J μ) 1 (partialT μ F) (partialT μ H) (dF μ) dH
    rw [one_smul, one_mul] at t
    refine t.symm.trans ?_
    have e : partialT μ F + partialT μ H = partialT μ (F + H) := (map_add _ F H).symm
    have s := sep_comb 1 (dF μ) dH
    rw [one_smul, e] at s
    rw [List.nil_append, e]
    refine wrap_zero hd R P s fun x hx => wrap_pderiv_zero (F + H) _ (c := 1) ?_
    filter_upwards [(isOpen_cube d).mem_nhds hx] with z hz using total z hz
  have s := Finset.sum_congr (s₁ := Finset.univ) rfl fun μ _ => z μ
  rw [Finset.sum_add_distrib, flux_zero R cJ hH, add_zero, Finset.sum_const_zero] at s
  exact s

end TorusSum
