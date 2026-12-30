import RealFlux.Data
import LatticeDag.Energy

/-! # The flux at real time

The vacuum value of the anticommutator of the charge of `J̄` with `J` is the Euclidean flux of `J̄` around `J`. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap InnerProductSpace
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeDag.FieldNodes LatticeDag.Energy LatticeGap.Xi

namespace RealFlux

/-! ## Integrals over two points -/

theorem e4_preserving : MeasurePreserving e4 := by
  have a := ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm)
  have b := (EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).symm
  have c := b.comp a
  convert c using 1
  funext p
  ext μ
  refine Fin.cases ?_ (fun k => ?_) μ <;> rfl

theorem two_points (F : (Fin 2 → E4) → ℂ) : ∫ x, F x = ∫ z : Pt × Pt, F ![e4 z.1, e4 (z.2 + z.1)] := by
  have a := (MeasurePreserving.symm _ (volume_preserving_finTwoArrow E4)).integral_comp' (g := F)
  have b := (e4_preserving.prod e4_preserving).integral_comp (e4L.toHomeomorph.prodCongr e4L.toHomeomorph).measurableEmbedding
    fun y : E4 × E4 => F ![y.1, y.2]
  have inv : (volume : Measure Pt).IsAddLeftInvariant := inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure X3)).IsAddLeftInvariant
  have c := (measurePreserving_prod_add (volume : Measure Pt) (volume : Measure Pt)).integral_comp
    (MeasurableEquiv.shearAddRight Pt).measurableEmbedding fun z : Pt × Pt => F ![e4 z.1, e4 z.2]
  calc ∫ x, F x = ∫ y : E4 × E4, F ![y.1, y.2] := a.symm
    _ = ∫ z : Pt × Pt, F ![e4 z.1, e4 z.2] := b.symm
    _ = _ := c.symm.trans (integral_congr_ae (Eventually.of_forall fun z => by simp only [add_comm z.2 z.1]))

theorem two_points' (F : (Fin 2 → E4) → ℂ) : ∫ x, F x = ∫ z : Pt × Pt, F ![e4 (z.2 + z.1), e4 z.1] := by
  have sw := (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => E4) (Equiv.swap 0 1)).integral_comp' (g := F)
  rw [← sw, two_points]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  congr 1
  funext j
  have : ∀ (u : Fin 2 → E4) j, (MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => E4) (Equiv.swap 0 1)) u j = u (Equiv.swap 0 1 j) := fun u j => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (e := Equiv.swap (0 : Fin 2) 1) (β := fun _ => E4) u (Equiv.swap 0 1 j)
    simpa using this
  rw [this]
  fin_cases j <;> simp

/-! ## The test functions in coordinates -/

theorem test_smooth (h : Test) : ContDiff ℝ ∞ fun p => h (e4 p) := (h.smooth ⊤).comp e4_smooth

theorem test_compact {h : Test} (hc : HasCompactSupport h) : HasCompactSupport fun p => h (e4 p) :=
  hc.comp_homeomorph e4L.toHomeomorph

theorem test_deriv (h : Test) (p q : Pt) (ν : Fin 4) :
    fderiv ℝ (fun p => h (e4 (p + q))) p (dir ν) = partialT ν h (e4 (p + q)) := by
  have a : HasFDerivAt (h : E4 → ℂ) (fderiv ℝ h (e4 (p + q))) (e4 (p + q)) := (h.differentiable _).hasFDerivAt
  have b : HasFDerivAt (fun p => e4 (p + q)) (e4L : Pt →L[ℝ] E4) p := by
    have := (e4L.hasFDerivAt (x := p + q)).comp p ((hasFDerivAt_id p).add_const q)
    rwa [ContinuousLinearMap.comp_id] at this
  have := (a.comp p b).fderiv
  rw [show ((h : E4 → ℂ) ∘ fun p => e4 (p + q)) = fun p => h (e4 (p + q)) from rfl] at this
  rw [this, ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, e4L_apply, e4_dir]
  rfl

theorem profile_time {τ r : ℝ} {f : Test} (hf : ChargeProfile τ r f) : 0 ≤ τ := by
  obtain ⟨-, η, χ, -, sη, oη, -⟩ := hf
  by_contra n
  have : ∀ t, η t = 0 := fun t => image_eq_zero_of_nmem_tsupport fun q => by have := sη q; linarith [this.1, this.2]
  simp [this] at oη

theorem profile_coordinates {τ r : ℝ} {f : Test} (hf : ChargeProfile τ r f) : ∃ η : ℝ → ℂ, Profile (fun p => f (e4 p)) η τ r := by
  obtain ⟨fc, η, χ, hη, sη, oη, hχ⟩ := hf
  have out : ∀ t, τ < |t| → η t = 0 := fun t ht => image_eq_zero_of_nmem_tsupport fun q => absurd (abs_le.2 (sη q)) (not_le.2 ht)
  have form : ∀ t x, f (e4 (t, x)) = ((η t * χ x : ℝ) : ℂ) := fun t x => hη _
  refine ⟨fun t => (η t : ℂ), test_smooth f, test_compact fc, fun t x hx => ?_, fun t x ht => ?_, ?_⟩
  · rw [form, hχ x (by rw [← r3_sq]; exact pow_le_pow_left₀ (r3_nonneg x) hx 2), mul_one]
  · rw [form, out t ht]; simp
  · rw [integral_complex_ofReal, oη]; simp

/-! ## The leaf -/

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem odd_up (hB : Built S G o M) {V : Label} (h : M.T.par (M.read V) = -M.read V) : OddUp G o V := by
  rw [OddUp, ← hB.ker, LinearMap.mem_ker, map_add, Ops.par, ← hB.rot]
  exact (congrArg (· + M.read V) h).trans (neg_add_cancel _)

/-- The Euclidean side, for one field `g`. -/
theorem euclid_side (hA : Axioms S G o) {B : Label} {A : Fin 4 → Label} (oB : OddUp G o B) (oA : ∀ ν, OddUp G o (A ν))
    (cu : Current (cur G B A)) {g h : Test} (gc : HasCompactSupport g) (hp : Plateau h g) {L : ℂ}
    (hL : ∀ q, g (e4 q) ≠ 0 → ∫ p, flux (cur G B A) (fun p => h (e4 (p + q))) p = -L) :
    ∑ ν, ∫ x : Fin 2 → E4, G 2 x ![A ν, B] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j) = (∫ q, g (e4 q)) * L := by
  obtain ⟨hc, O, oO, gO, h1⟩ := hp
  let D : Fin 4 → Pt → ℂ := fun ν p => partialT ν h (e4 p)
  have cD : ∀ ν, Continuous (D ν) := fun ν => (partialT ν h).continuous.comp e4_continuous
  have sD : ∀ ν, HasCompactSupport (D ν) := fun ν => test_compact (hc.fderiv_apply ℝ (EuclideanSpace.single ν 1))
  have D0 : ∀ ν, ∀ y ∈ O, partialT ν h y = 0 := fun ν y hy => by
    have : (h : E4 → ℂ) =ᶠ[𝓝 y] fun _ => 1 := eventually_of_mem (oO.mem_nhds hy) h1
    have e : partialT ν h y = fderiv ℝ h y (EuclideanSpace.single ν 1) := rfl
    rw [e, this.fderiv_eq]; simp
  let Φ : Fin 4 → Pt × Pt → ℂ := fun ν z => g (e4 z.1) * (cur G B A ν z.2 * D ν (z.2 + z.1))
  have cΦ : ∀ ν, Continuous (Φ ν) := fun ν => continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z.2 = 0
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      by_cases gz : e4 z.1 ∈ tsupport g
      · have : ∀ᶠ w : Pt × Pt in 𝓝 z, e4 (w.2 + w.1) ∈ O :=
          (Continuous.tendsto (f := fun w : Pt × Pt => e4 (w.2 + w.1)) (e4_continuous.comp (by fun_prop)) z).eventually
            (oO.mem_nhds (by rw [hz, zero_add]; exact gO gz))
        filter_upwards [this] with w hw
        simp [Φ, D, D0 ν _ hw]
      · have : ∀ᶠ w : Pt × Pt in 𝓝 z, e4 w.1 ∈ (tsupport g)ᶜ :=
          (Continuous.tendsto (f := fun w : Pt × Pt => e4 w.1) (e4_continuous.comp continuous_fst) z).eventually
            ((isClosed_tsupport _).isOpen_compl.mem_nhds gz)
        filter_upwards [this] with w hw
        simp [Φ, image_eq_zero_of_nmem_tsupport hw]
    · refine ContinuousAt.mul (g.continuous.comp (e4_continuous.comp continuous_fst)).continuousAt (ContinuousAt.mul ?_ ?_)
      · exact (cu.at ν hz).continuousAt.comp (f := fun z : Pt × Pt => z.2) continuousAt_snd
      · exact ((cD ν).comp (continuous_snd.add continuous_fst)).continuousAt
  have sg : HasCompactSupport fun p => g (e4 p) := test_compact gc
  have iΦ : ∀ ν, Integrable (Φ ν) := fun ν => (cΦ ν).integrable_of_hasCompactSupport <| by
    refine HasCompactSupport.intro (K := (fun z : Pt × Pt => (z.1, z.2 - z.1)) '' (tsupport (fun p => g (e4 p)) ×ˢ tsupport (D ν)))
      ((sg.isCompact.prod (sD ν).isCompact).image (by fun_prop)) fun z hz => ?_
    by_contra n
    have n1 : g (e4 z.1) ≠ 0 := left_ne_zero_of_mul n
    have n2 : D ν (z.2 + z.1) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul n)
    exact hz ⟨(z.1, z.2 + z.1), ⟨subset_tsupport (fun p => g (e4 p)) n1, subset_tsupport _ n2⟩, by simp⟩
  have one : ∀ ν, ∫ x : Fin 2 → E4, G 2 x ![A ν, B] * ∏ j, (![partialT ν h, g] : Fin 2 → Test) j (x j) = -∫ z, Φ ν z := fun ν => by
    rw [two_points', ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Φ, D]
    by_cases gz : g (e4 z.1) = 0
    · simp [gz]
    by_cases hz : z.2 = 0
    · rw [hz, zero_add, D0 ν _ (gO (subset_tsupport _ gz))]; simp
    · have ne : z.2 + z.1 ≠ z.1 := fun e => hz (by simpa using e)
      rw [shift_point hA.trans _ _ ne, show z.1 - (z.2 + z.1) = -z.2 by abel, exchange hA oB (oA ν) hz, cur]
      ring
  simp only [one]
  rw [Finset.sum_neg_distrib, ← integral_finset_sum _ fun ν _ => iΦ ν,
    show (volume : Measure (Pt × Pt)) = (volume : Measure Pt).prod volume from rfl, integral_prod _ (integrable_finset_sum _ fun ν _ => iΦ ν),
    ← integral_neg, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [Φ]
  by_cases gz : g (e4 q) = 0
  · simp [gz]
  have : ∀ p, ∑ ν, g (e4 q) * (cur G B A ν p * D ν (p + q)) = g (e4 q) * flux (cur G B A) (fun p => h (e4 (p + q))) p := fun p => by
    have e : flux (cur G B A) (fun p => h (e4 (p + q))) p = ∑ ν, cur G B A ν p * fderiv ℝ (fun p => h (e4 (p + q))) p (dir ν) := by
      rw [Fin.sum_univ_succ]; rfl
    rw [e, ← Finset.mul_sum]
    simp only [test_deriv, D]
  simp only [this]
  rw [integral_const_mul, hL q gz]; ring

/-- The leaf `FluxAtRealTime`. -/
theorem fluxAtRealTime : FluxAtRealTime := by
  intro S G o M hA hB hodd V Vb names α' μ α g f h ρ τ r hg hr hf hp
  by_cases g0 : ∃ x, g x ≠ 0
  swap
  · have : g = 0 := by ext x; by_contra n; exact g0 ⟨x, n⟩
    subst this
    simp [Fin.prod_univ_two]
  obtain ⟨x₀, hx₀⟩ := g0
  have ρ0 : 0 < ρ := lt_of_le_of_lt (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (hg x₀ (subset_tsupport _ hx₀))
  have gc : HasCompactSupport g := compact_of_diamond hg
  set B := V μ α with hBdef
  set A : Fin 4 → Label := fun ν => Vb ν α' with hAdef
  have oB : OddUp G o B := odd_up hB (by rw [(names μ α).1]; exact (hodd.1 μ α).1)
  have oA : ∀ ν, OddUp G o (A ν) := fun ν => odd_up hB (by rw [hAdef]; simp only; rw [(names ν α').2]; exact (hodd.1 ν α').2)
  have cons : ∑ ν, o.der ν (A ν) ∈ null G := by
    rw [← hB.ker, LinearMap.mem_ker, map_sum]
    simp only [← hB.der, hAdef, (names _ α').2]
    exact hodd.2 α'
  have cu := cur_current hA B A cons
  have sd := sides hA hB oB oA
  have τ0 := profile_time hf
  obtain ⟨η, pf⟩ := profile_coordinates hf
  -- cutoff functions
  have R0 : 0 < r - ρ := by linarith
  let b : ContDiffBump (0 : X3) := ⟨r - ρ, r - ρ + 1, R0, by linarith⟩
  let χ : X3 → ℂ := fun x => ((b x : ℝ) : ℂ)
  have cχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp b.contDiff
  have sχ : HasCompactSupport χ := b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero
  have χ1 : ∀ x, ‖χ x‖ ≤ 1 := fun x => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one
  have χin : ∀ x, r3 x ≤ r - ρ → χ x = 1 := fun x hx => by
    have : x ∈ Metric.closedBall (0 : X3) b.rIn := by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg R0.le]
      intro k
      refine le_trans ?_ hx
      exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    show ((b x : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall this, ofReal_one]
  have eχ : ∀ᶠ x in 𝓝 0, χ x = 1 := by
    filter_upwards [r3_continuous.continuousAt.eventually_lt continuousAt_const (by rw [r3_zero]; exact R0)] with x hx using χin x hx.le
  let b₀ : ContDiffBump (0 : Pt) := ⟨1, 2, one_pos, one_lt_two⟩
  have hL := flux_slices cu (h := fun p => ((b₀ p : ℝ) : ℂ)) (ofRealCLM.contDiff.comp b₀.contDiff)
    (b₀.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) ofReal_zero)
    (b₀.eventuallyEq_one.mono fun p hp => by simp [hp]) cχ.continuous sχ eχ
  set L : ℂ := -∫ p, flux (cur G B A) (fun p => ((b₀ p : ℝ) : ℂ)) p with hLdef
  -- the Euclidean side
  have right := euclid_side hA oB oA cu gc hp (L := L) fun q hq => by
    obtain ⟨hc, O, oO, gO, h1⟩ := hp
    have near : ∀ᶠ p in 𝓝 (0 : Pt), h (e4 (p + q)) = 1 := by
      have : ∀ᶠ p in 𝓝 (0 : Pt), e4 (p + q) ∈ O := (Continuous.tendsto (f := fun p => e4 (p + q)) (e4_continuous.comp (by fun_prop)) 0).eventually
        (oO.mem_nhds (by rw [zero_add]; exact gO (subset_tsupport _ hq)))
      filter_upwards [this] with p hp using h1 _ hp
    have t := flux_slices cu (h := fun p => h (e4 (p + q))) ((test_smooth h).comp (contDiff_id.add contDiff_const))
      ((test_compact hc).comp_homeomorph (Homeomorph.addRight q)) near cχ.continuous sχ eχ
    rw [← tendsto_nhds_unique t hL, neg_neg]
  -- the side at real time
  have cg : Continuous fun p => g (e4 p) := g.continuous.comp e4_continuous
  have sg : HasCompactSupport fun p => g (e4 p) := test_compact gc
  have cf : Continuous fun p => f (e4 p) := f.continuous.comp e4_continuous
  have sf : HasCompactSupport fun p => f (e4 p) := test_compact hf.1
  have lim := smeared_limit cu sd pf cg sg (fun p hp => hg (e4 p) (subset_tsupport _ hp)) hr τ0 ρ0 cχ sχ χ1 χin hL
  have l1 := (hB.continues 2 ![A 0, B]).2 ![f, g] fun j => by fin_cases j; exacts [hf.1, gc]
  have l2 := (hB.continues 2 ![B, A 0]).2 ![g, f] fun j => by fin_cases j; exacts [gc, hf.1]
  have sum := l1.add l2
  have left := tendsto_nhds_unique (sum.congr' ?_) lim
  · rw [right, ← left, ← inner_add_right]
    congr 1
    simp [List.ofFn_succ, hAdef, hBdef, (names _ _).1, (names _ _).2]
  · filter_upwards [self_mem_nhdsWithin] with e he
    have e0 : 0 < e := he
    have cu1 : Continuous fun p : Pt => up M B (A 0) (p.1 + e * I) p.2 :=
      sd.wp_cont.comp_continuous (f := fun p : Pt => ((p.1 + e * I : ℂ), p.2)) (by fun_prop) fun p => by simpa using e0
    have cd1 : Continuous fun p : Pt => down M B (A 0) (p.1 - e * I) p.2 :=
      sd.wm_cont.comp_continuous (f := fun p : Pt => ((p.1 - e * I : ℂ), p.2)) (by fun_prop) fun p => by simpa using e0
    have i1 := smear_integrable cu1 cf sf cg sg
    have i2 := smear_integrable cd1 cf sf cg sg
    rw [two_points', two_points]
    have p1 : ∀ z : Pt × Pt, M.W 2 ![A 0, B] (fun j μ => (((![e4 (z.2 + z.1), e4 z.1] : Fin 2 → E4) j μ : ℝ) : ℂ) +
        if μ = 0 then ((e * j.val : ℝ) : ℂ) * I else 0) * ∏ j, (![f, g] : Fin 2 → Test) j ((![e4 (z.2 + z.1), e4 z.1] : Fin 2 → E4) j) =
        -(g (e4 z.1) * (f (e4 (z.2 + z.1)) * down M B (A 0) (z.2.1 - e * I) z.2.2)) := fun z => by
      rw [difference hA hB _ _ _ _ e0, down]
      have a : (((z.1.1 - (z.2 + z.1).1 : ℝ) : ℂ) + e * I) = -(z.2.1 - e * I) := by push_cast [Prod.fst_add]; ring
      have b : (fun k => ((z.1.2 k - (z.2 + z.1).2 k : ℝ) : ℂ)) = fun k => ((-z.2.2 k : ℝ) : ℂ) := by funext k; simp
      rw [a, b]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have p2 : ∀ z : Pt × Pt, M.W 2 ![B, A 0] (fun j μ => (((![e4 z.1, e4 (z.2 + z.1)] : Fin 2 → E4) j μ : ℝ) : ℂ) +
        if μ = 0 then ((e * j.val : ℝ) : ℂ) * I else 0) * ∏ j, (![g, f] : Fin 2 → Test) j ((![e4 z.1, e4 (z.2 + z.1)] : Fin 2 → E4) j) =
        g (e4 z.1) * (f (e4 (z.2 + z.1)) * up M B (A 0) (z.2.1 + e * I) z.2.2) := fun z => by
      rw [difference hA hB _ _ _ _ e0, up]
      have a : (((z.2 + z.1).1 - z.1.1 : ℝ) : ℂ) = z.2.1 := by simp
      have b : (fun k => (((z.2 + z.1).2 k - z.1.2 k : ℝ) : ℂ)) = fun k => (z.2.2 k : ℂ) := by funext k; simp
      rw [a, b]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    simp only [p1, p2]
    have i3 : Integrable fun z : Pt × Pt => -(g (e4 z.1) * (f (e4 (z.2 + z.1)) * down M B (A 0) (z.2.1 - e * I) z.2.2)) := i2.neg
    rw [← integral_add i3 i1]
    have q1 : ∀ z : Pt × Pt, -(g (e4 z.1) * (f (e4 (z.2 + z.1)) * down M B (A 0) (z.2.1 - e * I) z.2.2)) +
        g (e4 z.1) * (f (e4 (z.2 + z.1)) * up M B (A 0) (z.2.1 + e * I) z.2.2) =
        g (e4 z.1) * (f (e4 (z.2 + z.1)) * two (up M B (A 0)) (down M B (A 0)) e z.2) := fun z => by rw [two]; ring
    simp only [q1]
    rw [show (volume : Measure (Pt × Pt)) = (volume : Measure Pt).prod volume from rfl,
      integral_prod _ (smear_integrable (two_continuous sd e0) cf sf cg sg)]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp only [integral_const_mul])

end RealFlux
