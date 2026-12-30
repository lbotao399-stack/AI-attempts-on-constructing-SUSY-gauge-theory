import WardReal.Flux

/-! # The charge around one field, between Euclidean points

`charge_of`: the functions of `Flux.lean` satisfy `Charge`. The jump of the charge at the time of the field is the function with the varied field. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge
open RealFlux (X3 Pt e4 e4L r3 holo_integral integral_on)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

variable {k m : ℕ} {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {La : Fin k → Label} {Lb : Fin m → Label} {P : Fin 4 → Label} {Q Q' : Label} {s : ℂ}
  {R : ℝ} {aE : Fin k → E4} {bE : Fin m → E4} {A : Set X3} {χ : X3 → ℂ} {y : X3}

/-- The labels of the fields without the current. -/
def rl (M : Mixture) (La : Fin k → Label) (Q : Label) (Lb : Fin m → Label) : Fin (k + (m + 1)) → M.T.L :=
  Fin.append (fun j => M.read (La j)) (Fin.cons (M.read Q) fun j => M.read (Lb j))

/-- The points of the fields without the current. -/
def rp (aE : Fin k → E4) (bE : Fin m → E4) (σ : ℝ) (y : X3) : Fin (k + (m + 1)) → E4 := Fin.append aE (Fin.cons (e4 (σ, y)) bE)

/-- The current in space and time around the field. -/
def gam (B : Built S G o M) (La : Fin k → Label) (P : Fin 4 → Label) (Q : Label) (Lb : Fin m → Label) (aE : Fin k → E4) (bE : Fin m → E4) (σ : ℝ) (y : X3) :
    Fin 4 → Pt → ℂ :=
  kern (kernelOf G M B.onto) (fun μ => M.read (P μ)) (Wedge.pi k m) (rl M La Q Lb) (rp aE bE σ y)

theorem rp_off (fit : Fit R (euclid aE) (euclid bE)) (σ : ℝ) (y : X3) (p : Pt) (h1 : |p.1| < R) (h2 : p ≠ (σ, y)) :
    ∀ c, e4 p ≠ rp aE bE σ y c := fun c => by
  by_cases e : c = Fin.natAdd k 0
  · subst e
    simp only [rp, Fin.append_right, Fin.cons_zero]
    exact fun q => h2 (e4L.injective q)
  · exact rest_away fit y c e p h1

theorem gam_current (ax : Axioms S G o) (B : Built S G o M) (dP : ∑ μ, M.T.der μ (M.read (P μ)) = 0) (fit : Fit R (euclid aE) (euclid bE)) {σ : ℝ}
    (hσ : |σ| < R) : CurrentOff R (σ, y) (gam B La P Q Lb aE bE σ y) :=
  kern_current (clauses ax.points ax.trans ax.rot ax.der B) dP (rest_injective fit (abs_lt.1 hσ).1 (abs_lt.1 hσ).2 y) (rp_off fit σ y)

/-- The charge at imaginary times. -/
theorem chg_axis (ax : Axioms S G o) (B : Built S G o M) (st : ∀ μ, Statistics o Q (P μ) s) (fit : Fit R (euclid aE) (euclid bE)) {τ σ : ℝ}
    (h1 : |τ| < R) (h2 : |σ| < R) (ne : τ ≠ σ) :
    chg (M.W _) La P Q Lb s (euclid aE) (euclid bE) χ (τ * I) (σ * I) y = charge (gam B La P Q Lb aE bE σ y) χ τ := by
  rw [chg, wt, charge, ← integral_on (S := tsupport χ) fun x hx => by rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [two_kern ax B st fit h1 h2 ne]
  rfl

/-- The flux through the sides at imaginary times. -/
theorem sid_axis (ax : Axioms S G o) (B : Built S G o M) (dP : ∑ μ, M.T.der μ (M.read (P μ)) = 0) (st : ∀ μ, Statistics o Q (P μ) s)
    (fit : Fit R (euclid aE) (euclid bE)) (hχ : ContDiff ℝ ∞ χ)
    (hA : IsCompact A) (A0 : ∀ x, x ∉ A → fderiv ℝ χ x = 0) {τ σ : ℝ} (h1 : |τ| < R) (h2 : |σ| < R) (ne : τ ≠ σ) :
    I * sid (M.W _) La P Q Lb s (euclid aE) (euclid bE) A χ (τ * I) (σ * I) y = sides (gam B La P Q Lb aE bE σ y) χ τ := by
  have cur := (gam_current (La := La) (Lb := Lb) (Q := Q) (y := y) ax B dP fit h2).at_times
  have cd : ∀ l : Fin 3, Continuous fun x => fderiv ℝ χ x (Pi.single l 1) := fun l => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hτ : τ ∈ times R σ := ⟨h1, ne⟩
  have cg (ν : Fin 4) : Continuous fun x : X3 => gam B La P Q Lb aE bE σ y ν (τ, x) := continuous_iff_continuousAt.2 fun x =>
    (cur.at (times_open R σ) ν hτ).continuousAt.comp (f := fun x : X3 => ((τ, x) : Pt)) (by fun_prop)
  have e : sides (gam B La P Q Lb aE bE σ y) χ τ = ∑ l : Fin 3, ∫ x in A, gam B La P Q Lb aE bE σ y l.succ (τ, x) * fderiv ℝ χ x (Pi.single l 1) := by
    rw [sides, ← integral_on (S := A) fun x hx => by simp [A0 x hx]]
    exact integral_finset_sum _ fun l _ => ((cg _).mul (cd l)).continuousOn.integrableOn_compact hA
  rw [e, sid, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [two_kern ax B st fit h1 h2 ne]
  rfl

/-- The derivative of the charge, where the order of the two times is fixed. -/
theorem chg_deriv (ax : Axioms S G o) (B : Built S G o M) (dP : ∑ μ, M.T.der μ (M.read (P μ)) = 0) (st : ∀ μ, Statistics o Q (P μ) s)
    (fit : Fit R (euclid aE) (euclid bE)) (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ)
    (hA : IsCompact A) (A0 : ∀ x, x ∉ A → fderiv ℝ χ x = 0) {Z : Set (ℝ × ℝ)} (oZ : IsOpen Z) (cZ : Convex ℝ Z) (hZ : Sided R Z)
    {v ζ : ℂ} (h : (v.im, ζ.im) ∈ Z) :
    HasDerivAt (fun v => chg (M.W _) La P Q Lb s (euclid aE) (euclid bE) χ v ζ y) (sid (M.W _) La P Q Lb s (euclid aE) (euclid bE) A χ v ζ y) v := by
  have cd : ∀ l : Fin 3, Continuous fun x => fderiv ℝ χ x (Pi.single l 1) := fun l => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have pre1 (ζ : ℂ) : IsOpen {v : ℂ | (v.im, ζ.im) ∈ Z} := oZ.preimage (by fun_prop : Continuous fun v : ℂ => ((v.im, ζ.im) : ℝ × ℝ))
  have pre2 (v : ℂ) : IsOpen {ζ : ℂ | (v.im, ζ.im) ∈ Z} := oZ.preimage (by fun_prop : Continuous fun ζ : ℂ => ((v.im, ζ.im) : ℝ × ℝ))
  have out (τ σ : ℝ) (q : (τ, σ) ∈ Z) : |τ| < R ∧ |σ| < R ∧ τ ≠ σ := by
    have := hZ.dom (v := τ * I) (ζ := σ * I) (by simpa using q) 0 0
    obtain ⟨p1, p2, p3⟩ := this
    refine ⟨by simpa using p1, by simpa using p2, ?_⟩
    rcases hZ with h | h
    · exact (h _ q).2.1.ne
    · exact (h _ q).2.1.ne'
  refine deriv_of_axis oZ cZ (F := fun v ζ => chg (M.W _) La P Q Lb s (euclid aE) (euclid bE) χ v ζ y)
    (H := fun v ζ => sid (M.W _) La P Q Lb s (euclid aE) (euclid bE) A χ v ζ y) (fun ζ => ?_) (fun v => ?_) (fun ζ => ?_) (fun v => ?_) ?_ (fun τ σ q => ?_) h
  · exact wt_holo ax B (st 0) fit cχ hχ.continuous hZ (pre1 ζ) (v := fun v => v) (ζ := fun _ => ζ) differentiable_id (differentiable_const _)
      (fun u hu => hu) y
  · exact wt_holo ax B (st 0) fit cχ hχ.continuous hZ (pre2 v) (v := fun _ => v) (ζ := fun ζ => ζ) (differentiable_const _) differentiable_id
      (fun u hu => hu) y
  · exact (DifferentiableOn.sum fun l _ => wt_holo ax B (st l.succ) fit hA (cd l) hZ (pre1 ζ) (v := fun v => v) (ζ := fun _ => ζ) differentiable_id
      (differentiable_const _) (fun u hu => hu) y).const_mul _
  · exact (DifferentiableOn.sum fun l _ => wt_holo ax B (st l.succ) fit hA (cd l) hZ (pre2 v) (v := fun _ => v) (ζ := fun ζ => ζ)
      (differentiable_const _) differentiable_id (fun u hu => hu) y).const_mul _
  · refine continuousOn_const.mul (continuousOn_finset_sum _ fun l _ => ?_)
    exact wt_cont ax B (st l.succ) hA (cd l) (v := fun p : ℂ × ℂ => p.1) (ζ := fun p => p.2) (y := fun _ => y) (c := fun _ => euclid bE)
      continuous_fst continuous_snd continuous_const continuous_const (fun _ _ => fit) fun p hp x _ => hZ.dom hp x y
  · obtain ⟨h1, h2, ne⟩ := out τ σ q
    have a := charge_deriv (gam_current (La := La) (Lb := Lb) (Q := Q) (y := y) ax B dP fit h2) hχ cχ (s := τ) ⟨h1, ne⟩
    simp only
    rw [sid_axis ax B dP st fit hχ hA A0 h1 h2 ne]
    refine a.congr_of_eventuallyEq ?_
    filter_upwards [(times_open R σ).mem_nhds ⟨h1, ne⟩] with t ht
    exact chg_axis ax B st fit ht.1 h2 ht.2

/-- The varied field at imaginary times. -/
theorem one_axis (B : Built S G o M) (fit : Fit R (euclid aE) (euclid bE)) {σ : ℝ} (h2 : |σ| < R) (y : X3) :
    one (M.W _) La Q' Lb (euclid aE) (euclid bE) (σ * I) y = kernelOf G M B.onto _ (rp aE bE σ y) (rl M La Q' Lb) := by
  have e : (Fin.append (euclid aE) (Fin.cons (pt (σ * I) y) (euclid bE) : Fin (m + 1) → Fin 4 → ℂ)) = euclid (rp aE bE σ y) := by
    funext l
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · funext μ
      simp only [euclid, rp, Fin.append_left]
    · refine Fin.cases ?_ (fun l => ?_) l
      · funext μ
        refine Fin.cases ?_ (fun j => ?_) μ <;> simp [euclid, rp, pt, Fin.succ_ne_zero]
      · funext μ
        simp only [euclid, rp, Fin.append_right, Fin.cons_succ]
  have t := one_tube fit (ζ := σ * I) (by simpa using (abs_lt.1 h2).1) (by simpa using (abs_lt.1 h2).2) y
  rw [e] at t
  rw [one, e, value_read B _ (ordered t)]
  congr 1
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [rl, Fin.append_left]
  · refine Fin.cases ?_ (fun l => ?_) l <;> simp [rl]

variable {om : Word M.T.L → ℂ} {δ : Module.End ℂ M.T.L}

/-- **The charge around the field.** -/
theorem charge_of (ax : Axioms S G o) (B : Built S G o M) (oP : ∀ μ, M.T.par (M.read (P μ)) = -M.read (P μ))
    (dP : ∑ μ, M.T.der μ (M.read (P μ)) = 0) (r : Rep (kernelOf G M B.onto) om) (w : Ward M.T om (fun μ => M.read (P μ)) δ)
    (hQ : Homg M.T (M.read Q)) (hQ' : M.read Q' = δ (M.read Q)) (st : ∀ μ, Statistics o Q (P μ) s) (fit : Fit R (euclid aE) (euclid bE))
    (hχ : ContDiff ℝ ∞ χ) (cχ : HasCompactSupport χ) (hA : IsCompact A) (A0 : ∀ x, x ∉ A → fderiv ℝ χ x = 0) (χ1 : ∀ᶠ x in 𝓝 y, χ x = 1) {N : ℝ}
    (far : ∀ x ∈ A, N ≤ r3 (x - y)) :
    Charge R N (fun v ζ => chg (M.W _) La P Q Lb s (euclid aE) (euclid bE) χ v ζ y) (fun v ζ => chg (M.W _) La P Q Lb s (euclid aE) (euclid bE) χ v ζ y)
      (fun v ζ => sid (M.W _) La P Q Lb s (euclid aE) (euclid bE) A χ v ζ y) (fun ζ => one (M.W _) La Q' Lb (euclid aE) (euclid bE) ζ y) := by
  have cd : ∀ l : Fin 3, Continuous fun x => fderiv ℝ χ x (Pi.single l 1) := fun l => (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  let Z₁ : Set (ℝ × ℝ) := {q | -R < q.1} ∩ {q | q.1 - q.2 < 0} ∩ {q | q.2 < R}
  let Z₂ : Set (ℝ × ℝ) := {q | -R < q.2} ∩ {q | q.2 - q.1 < 0} ∩ {q | q.1 < R}
  have oZ₁ : IsOpen Z₁ := ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const)).inter
    (isOpen_lt continuous_snd continuous_const)
  have oZ₂ : IsOpen Z₂ := ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)).inter
    (isOpen_lt continuous_fst continuous_const)
  have l1 : IsLinearMap ℝ fun q : ℝ × ℝ => q.1 := (LinearMap.fst ℝ ℝ ℝ).isLinear
  have l2 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 := (LinearMap.snd ℝ ℝ ℝ).isLinear
  have l3 : IsLinearMap ℝ fun q : ℝ × ℝ => q.1 - q.2 := (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear
  have l4 : IsLinearMap ℝ fun q : ℝ × ℝ => q.2 - q.1 := (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear
  have cZ₁ : Convex ℝ Z₁ := ((convex_halfSpace_gt l1 _).inter (convex_halfSpace_lt l3 _)).inter (convex_halfSpace_lt l2 _)
  have cZ₂ : Convex ℝ Z₂ := ((convex_halfSpace_gt l2 _).inter (convex_halfSpace_lt l4 _)).inter (convex_halfSpace_lt l1 _)
  have hZ₁ : Sided R Z₁ := .inl fun q hq => ⟨hq.1.1, sub_neg.1 hq.1.2, hq.2⟩
  have hZ₂ : Sided R Z₂ := .inr fun q hq => ⟨hq.1.1, sub_neg.1 hq.1.2, hq.2⟩
  constructor
  · refine continuousOn_const.mul (continuousOn_finset_sum _ fun l _ => ?_)
    exact wt_cont ax B (st l.succ) hA (cd l) (v := fun p : ℂ × ℂ => p.1) (ζ := fun p => p.2) (y := fun _ => y) (c := fun _ => euclid bE)
      continuous_fst continuous_snd continuous_const continuous_const (fun _ _ => fit) fun p hp x hx => ⟨hp.1, hp.2.1, .inr (hp.2.2.trans_le (far x hx))⟩
  · exact fun v ζ h1 h2 h3 _ => chg_deriv ax B dP st fit hχ cχ hA A0 oZ₁ cZ₁ hZ₁ ⟨⟨h1, sub_neg.2 h2⟩, h3⟩
  · exact fun v ζ h1 h2 h3 _ => chg_deriv ax B dP st fit hχ cχ hA A0 oZ₂ cZ₂ hZ₂ ⟨⟨h1, sub_neg.2 h2⟩, h3⟩
  · intro ε hε
    refine wt_holo ax B (st 0) fit cχ hχ.continuous hZ₁ ?_ (v := fun ζ => ζ - ε * I) (ζ := fun ζ => ζ) (differentiable_id.sub_const _) differentiable_id
      (fun u hu => ⟨⟨by simpa using hu.1, by simpa using hε⟩, hu.2⟩) y
    exact (isOpen_lt continuous_const (by fun_prop : Continuous fun ζ : ℂ => ζ.im - ε)).inter (isOpen_lt continuous_im continuous_const)
  · intro ε hε
    refine wt_holo ax B (st 0) fit cχ hχ.continuous hZ₂ ?_ (v := fun ζ => ζ + ε * I) (ζ := fun ζ => ζ) (differentiable_id.add_const _) differentiable_id
      (fun u hu => ⟨⟨hu.1, by simpa using hε⟩, by simpa using hu.2⟩) y
    exact (isOpen_lt continuous_const continuous_im).inter (isOpen_lt (by fun_prop : Continuous fun ζ : ℂ => ζ.im + ε) continuous_const)
  · exact (B.continues _ _).1.comp (one_differentiable _ (pt_differentiable differentiable_id y)).differentiableOn fun ζ hζ =>
      one_tube fit (abs_lt.1 hζ).1 (abs_lt.1 hζ).2 y
  · intro σ hσ
    have cl := clauses ax.points ax.trans ax.rot ax.der B
    have up : update (rl M La Q Lb) (Fin.natAdd k 0) (δ (rl M La Q Lb (Fin.natAdd k 0))) = rl M La Q' Lb := by
      funext c
      refine Fin.addCases (fun c => ?_) (fun c => Fin.cases ?_ (fun c => ?_) c) c
      · rw [update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        simp only [rl, Fin.append_left]
      · rw [update_self]; simp only [rl, Fin.append_right, Fin.cons_zero, hQ']
      · rw [update_of_ne (fun e => by have := congrArg Fin.val e; simp at this)]
        simp only [rl, Fin.append_right, Fin.cons_succ]
    have j := kern_jump (i := Wedge.pi k m) (v := rl M La Q Lb) (y := rp aE bE σ y) (Y := (σ, y)) cl r oP dP w (Fin.natAdd k 0) (by simp [Wedge.pi])
      (by simpa only [rl, Fin.append_right, Fin.cons_zero] using hQ) (rest_injective fit (abs_lt.1 hσ).1 (abs_lt.1 hσ).2 y)
      (by simp only [rp, Fin.append_right, Fin.cons_zero]) hσ (fun a ha p hp => rest_away fit y a ha p hp) hχ cχ χ1
    rw [up] at j
    simp only [one_axis B fit hσ y]
    refine j.congr' ?_
    have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < R - |σ| := (eventually_lt_nhds (sub_pos.2 hσ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ev, self_mem_nhdsWithin] with ε h1 h0
    have h0 : 0 < ε := h0
    have a1 := neg_abs_le σ
    have a2 := le_abs_self σ
    have e1 := chg_axis (La := La) (Lb := Lb) (Q := Q) (χ := χ) (y := y) ax B st fit (τ := σ - ε) (abs_lt.2 ⟨by linarith, by linarith⟩) hσ (by linarith)
    have e2 := chg_axis (La := La) (Lb := Lb) (Q := Q) (χ := χ) (y := y) ax B st fit (τ := σ + ε) (abs_lt.2 ⟨by linarith, by linarith⟩) hσ (by linarith)
    have c1 : (((σ - ε : ℝ) : ℂ) * I) = σ * I - ε * I := by push_cast; ring
    have c2 : (((σ + ε : ℝ) : ℂ) * I) = σ * I + ε * I := by push_cast; ring
    rw [c1] at e1
    rw [c2] at e2
    simp only [e1, e2]
    rfl

end WardReal
