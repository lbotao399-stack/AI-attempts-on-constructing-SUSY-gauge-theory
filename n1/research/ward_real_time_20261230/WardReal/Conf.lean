import WardReal.Ext
import RealFlux.Core

/-! # The current and the field between fixed points

`cf a p q b` are the points `a`, then `p`, `q`, then `b`. The points `p = pt v x` of the current and `pt ζ y` of the field have real space parts. As long as the
imaginary parts of the two times are between `-K` and `K`, the only condition for the tube is the order of the two times. -/

noncomputable section

open scoped Topology ComplexConjugate
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeDag LatticeDag.FieldNodes Recon Recon.Wedge
open RealFlux (X3 r3 r3_continuous r3_nonneg r3_norm)

namespace WardReal

/-- A point with the complex time `v` and the real space part `x`. -/
def pt (v : ℂ) (x : X3) : Fin 4 → ℂ := Fin.cons v fun k => (x k : ℂ)

theorem pt_zero (v : ℂ) (x : X3) : pt v x 0 = v := rfl
theorem pt_succ (v : ℂ) (x : X3) (s : Fin 3) : pt v x s.succ = x s := rfl

/-- All points in their order. -/
def cf {k m : ℕ} (a : Fin k → Fin 4 → ℂ) (p q : Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) : Fin (k + (m + 1 + 1)) → Fin 4 → ℂ :=
  Fin.append a (Fin.cons p (Fin.cons q b))

/-- The labels in their order. -/
def lb {A : Type*} {k m : ℕ} (a : Fin k → A) (p q : A) (b : Fin m → A) : Fin (k + (m + 1 + 1)) → A := Fin.append a (Fin.cons p (Fin.cons q b))

theorem lb_swap {A : Type*} {k m : ℕ} (a : Fin k → A) (p q : A) (b : Fin m → A) :
    lb a p q b ∘ Equiv.swap (Wedge.pi k m) (pj k m) = lb a q p b := app_swap a p q b
theorem cf_swap {k m : ℕ} (a : Fin k → Fin 4 → ℂ) (p q : Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) :
    cf a p q b ∘ Equiv.swap (Wedge.pi k m) (pj k m) = cf a q p b := app_swap a p q b

theorem adj (k m : ℕ) : (Wedge.pi k m).val + 1 = (pj k m).val := by simp [Wedge.pi, pj]

theorem lb_i {A : Type*} {k m : ℕ} (a : Fin k → A) (p q : A) (b : Fin m → A) : lb a p q b (Wedge.pi k m) = p := by simp [lb, Wedge.pi]
theorem lb_j {A : Type*} {k m : ℕ} (a : Fin k → A) (p q : A) (b : Fin m → A) : lb a p q b (pj k m) = q := by
  simp only [lb, pj, Fin.append_right]; rfl

/-! ## The distance of the fixed points -/

/-- The fixed points are ordered, and there is room for imaginary times between `-K` and `K`. -/
structure Fit {k m : ℕ} (K : ℝ) (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) : Prop where
  left : ∀ c d : Fin k, c.val + 1 = d.val → Fwd fun μ => a d μ - a c μ
  right : ∀ c d : Fin m, c.val + 1 = d.val → Fwd fun μ => b d μ - b c μ
  low : ∀ c : Fin k, c.val + 1 = k → ∀ v x, -K < v.im → Fwd fun μ => pt v x μ - a c μ
  high : ∀ c : Fin m, c.val = 0 → ∀ v x, v.im < K → Fwd fun μ => b c μ - pt v x μ

theorem fwd_room {w : Fin 4 → ℂ} (h : Fwd w) : ∃ K > 0, ∀ u : Fin 4 → ℂ, (w 0).im - K < (u 0).im → (∀ s : Fin 3, (u s.succ).im ^ 2 = (w s.succ).im ^ 2) → Fwd u := by
  have h0 : 0 ≤ ∑ s : Fin 3, (w s.succ).im ^ 2 := by positivity
  have lt : √(∑ s : Fin 3, (w s.succ).im ^ 2) < (w 0).im := (Real.sqrt_lt' h.1).2 h.2
  refine ⟨(w 0).im - √(∑ s : Fin 3, (w s.succ).im ^ 2), by linarith, fun u hu hs => ?_⟩
  have p := Real.sqrt_nonneg (∑ s : Fin 3, (w s.succ).im ^ 2)
  have q : √(∑ s : Fin 3, (w s.succ).im ^ 2) < (u 0).im := by linarith
  refine ⟨by linarith, ?_⟩
  simp only [hs]
  exact (Real.sqrt_lt' (by linarith)).1 q

/-- There is room around the time zero for two vectors at complex points. -/
theorem exists_fit {k m : ℕ} {z : Fin k → Fin 4 → ℂ} {z' : Fin m → Fin 4 → ℂ} (hz : z ∈ tubeP k) (hz' : z' ∈ tubeP m) :
    ∃ K > 0, ∀ σ : ℝ, 0 ≤ σ → Fit K (bra z) (upAll σ z') := by
  rw [mem_tubeP] at hz hz'
  obtain ⟨K₁, h₁, H₁⟩ : ∃ K > 0, ∀ c : Fin k, c.val + 1 = k → ∀ v x, -K < v.im → Fwd fun μ => pt v x μ - bra z c μ := by
    cases k with
    | zero => exact ⟨1, one_pos, fun c => c.elim0⟩
    | succ k =>
      obtain ⟨K, K0, H⟩ := fwd_room (w := z 0) (hz.2 0 rfl)
      refine ⟨K, K0, fun c hc v x hv => H _ ?_ fun s => ?_⟩
      · have : c.rev = 0 := Fin.ext (by simp [Fin.val_rev]; omega)
        simp only [bra, this, pt_zero, sub_im, conj_im]; linarith
      · have : c.rev = 0 := Fin.ext (by simp [Fin.val_rev]; omega)
        simp [bra, this, pt_succ]
  obtain ⟨K₂, h₂, H₂⟩ : ∃ K > 0, ∀ σ : ℝ, 0 ≤ σ → ∀ c : Fin m, c.val = 0 → ∀ v x, v.im < K → Fwd fun μ => upAll σ z' c μ - pt v x μ := by
    cases m with
    | zero => exact ⟨1, one_pos, fun σ _ c => c.elim0⟩
    | succ m =>
      obtain ⟨K, K0, H⟩ := fwd_room (w := z' 0) (hz'.2 0 rfl)
      refine ⟨K, K0, fun σ hσ c hc v x hv => H _ ?_ fun s => ?_⟩
      · obtain rfl : c = 0 := Fin.ext hc
        simp [upAll, pt_zero]; linarith
      · obtain rfl : c = 0 := Fin.ext hc
        simp [upAll, pt_succ, Fin.succ_ne_zero]
  refine ⟨min K₁ K₂, lt_min h₁ h₂, fun σ hσ => ⟨fun c d cd => ?_, fun c d cd => ?_, fun c hc v x hv => H₁ c hc v x ?_, fun c hc v x hv => H₂ σ hσ c hc v x ?_⟩⟩
  · have := hz.1 d.rev c.rev (by simp [Fin.val_rev]; omega)
    simp only [bra, Fwd, Complex.sub_im, Complex.conj_im] at this ⊢
    simpa [sub_eq_add_neg, add_comm] using this
  · have := hz'.1 c d cd
    simpa [Fwd, upAll, Fin.succ_ne_zero] using this
  · have := min_le_left K₁ K₂; linarith
  · exact hv.trans_le (min_le_right _ _)

variable {k m : ℕ} {K : ℝ} {a : Fin k → Fin 4 → ℂ} {b : Fin m → Fin 4 → ℂ}

/-- All neighbours except the two in the middle. -/
theorem cf_others (h : Fit K a b) {v ζ : ℂ} (hv : -K < v.im) (hζ : ζ.im < K) (x y : X3) (c d : Fin (k + (m + 1 + 1))) (cd : c.val + 1 = d.val)
    (n : c ≠ Wedge.pi k m) : Fwd fun μ => cf a (pt v x) (pt ζ y) b d μ - cf a (pt v x) (pt ζ y) b c μ := by
  rcases nb_append c d cd with ⟨c, d, rfl, rfl, e⟩ | ⟨c, d, rfl, rfl, hc, hd⟩ | ⟨c, d, rfl, rfl, e⟩
  · simpa only [cf, Fin.append_left] using h.left c d e
  · obtain rfl : d = 0 := Fin.ext hd
    simpa only [cf, Fin.append_left, Fin.append_right, Fin.cons_zero] using h.low c hc v x hv
  · rcases nb_cons c d (by simpa using e) with ⟨d, rfl, rfl, hb⟩ | ⟨c, d, rfl, rfl, e⟩
    · exact absurd rfl n
    simp only [cf, Fin.append_right, Fin.cons_succ]
    rcases nb_cons c d (by simpa using e) with ⟨d, rfl, rfl, hb⟩ | ⟨c, d, rfl, rfl, e⟩
    · simpa only [Fin.cons_succ, Fin.cons_zero] using h.high d hb ζ y hζ
    · simpa only [Fin.cons_succ] using h.right c d (by simpa using e)

theorem cf_two (p q : Fin 4 → ℂ) (μ : Fin 4) : cf a p q b (pj k m) μ - cf a p q b (Wedge.pi k m) μ = q μ - p μ := by
  simp only [cf, Wedge.pi, pj, Fin.append_right]; rfl

theorem cf_tube (h : Fit K a b) {v ζ : ℂ} (hv : -K < v.im) (hvζ : v.im < ζ.im) (hζ : ζ.im < K) (x y : X3) :
    cf a (pt v x) (pt ζ y) b ∈ tube (k + (m + 1 + 1)) := by
  rw [mem_tube]
  intro c d cd
  by_cases n : c = Wedge.pi k m
  · subst n
    obtain rfl : d = pj k m := Fin.ext (by rw [← cd]; exact adj k m)
    simp only [cf_two, Fwd, pt_zero, pt_succ, sub_im, ofReal_im]
    refine ⟨by linarith, ?_⟩
    have : 0 < ζ.im - v.im := by linarith
    simp; positivity
  · exact cf_others h hv hζ x y c d cd n

theorem cf_wedge (h : Fit K a b) {v ζ : ℂ} (hv : -K < v.im) (e : v.im = ζ.im) (hζ : ζ.im < K) {x y : X3} (w : |v.re - ζ.re| < r3 (x - y)) :
    ∃ e : Fin 3 → ℝ, ∑ s, e s ^ 2 = 1 ∧ cf a (pt ζ y) (pt v x) b ∈ atWedge e (Wedge.pi k m) (pj k m) := by
  have r0 : 0 < r3 (x - y) := (abs_nonneg _).trans_lt w
  have sm : ∑ s, (x - y) s ^ 2 = r3 (x - y) ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
  refine ⟨fun s => (x - y) s / r3 (x - y), ?_, fun c d cd n => cf_others h (by rw [← e]; exact hv) (by rw [e]; exact hζ) y x c d cd n, fun μ => ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, sm]; exact div_self (by positivity)
  · rw [cf_two]
    refine Fin.cases ?_ (fun s => ?_) μ
    · simp [pt_zero, e]
    · simp [pt_succ]
  · simp only [cf_two, pt_zero, pt_succ, ← ofReal_sub, ofReal_re, sub_re]
    have : ∑ s, (x - y) s / r3 (x - y) * (x s - y s) = r3 (x - y) := by
      have : ∀ s, (x - y) s / r3 (x - y) * (x s - y s) = (x - y) s ^ 2 / r3 (x - y) := fun s => by simp only [Pi.sub_apply]; ring
      simp only [this, ← Finset.sum_div, sm]
      rw [_root_.sq, mul_self_div_self]
    rw [this]; exact w

/-! ## The function of the two points -/

theorem pt_continuous {Y : Type*} [TopologicalSpace Y] {f : Y → ℂ} {g : Y → X3} (hf : Continuous f) (hg : Continuous g) : Continuous fun y => pt (f y) (g y) := by
  refine continuous_pi fun μ => ?_
  refine Fin.cases ?_ (fun s => ?_) μ
  · simpa only [pt_zero] using hf
  · simpa only [pt_succ] using continuous_ofReal.comp ((continuous_apply s).comp hg)

theorem cf_continuous {Y : Type*} [TopologicalSpace Y] {f g : Y → Fin 4 → ℂ} {c : Y → Fin m → Fin 4 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hc : Continuous c) : Continuous fun y => cf a (f y) (g y) (c y) := by
  refine continuous_pi fun l => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [cf, Fin.append_left]; exact continuous_const
  · simp only [cf, Fin.append_right]
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l
    · simpa using hf
    · simpa using hg
    · simpa using (continuous_apply l).comp hc

theorem cf_differentiable {f g : ℂ → Fin 4 → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) : Differentiable ℂ fun y => cf a (f y) (g y) b := by
  refine differentiable_pi.2 fun l => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [cf, Fin.append_left]; exact differentiable_const _
  · simp only [cf, Fin.append_right]
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l
    · simpa using hf
    · simpa using hg
    · simp

theorem pt_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (x : X3) : Differentiable ℂ fun y => pt (f y) x := by
  refine differentiable_pi.2 fun μ => ?_
  refine Fin.cases ?_ (fun s => ?_) μ
  · simpa only [pt_zero] using hf
  · simp only [pt_succ]; exact differentiable_const _

/-- The matrix element with the current `P` at `(v, x)` and the field `Q` at `(ζ, y)`. Before the field it is the function in the tube, behind it the function with
the other order and the sign `s`. -/
def two (W : (Fin (k + (m + 1 + 1)) → Label) → (Fin (k + (m + 1 + 1)) → Fin 4 → ℂ) → ℂ) (La : Fin k → Label) (P Q : Label) (Lb : Fin m → Label) (s : ℂ)
    (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) (v ζ : ℂ) (x y : X3) : ℂ :=
  s * ext W (lb La Q P Lb) s (Wedge.pi k m) (pj k m) (cf a (pt ζ y) (pt v x) b)

variable {W : (Fin (k + (m + 1 + 1)) → Label) → (Fin (k + (m + 1 + 1)) → Fin 4 → ℂ) → ℂ} {La : Fin k → Label} {P Q : Label} {Lb : Fin m → Label} {s : ℂ}

theorem two_before (h : Fit K a b) (hs : s * s = 1) {v ζ : ℂ} (hv : -K < v.im) (hvζ : v.im < ζ.im) (hζ : ζ.im < K) (x y : X3) :
    two W La P Q Lb s a b v ζ x y = W (lb La P Q Lb) (cf a (pt v x) (pt ζ y) b) := by
  have t := cf_tube h hv hvζ hζ x y
  have t' : cf a (pt ζ y) (pt v x) b ∘ Equiv.swap (Wedge.pi k m) (pj k m) ∈ tube _ := by rw [cf_swap]; exact t
  have n : cf a (pt ζ y) (pt v x) b ∉ tube _ := fun h' => (tube_sign (adj k m) h').not_lt (swap_sign (adj k m) t')
  rw [two, ext, if_neg n, if_pos t', cf_swap, lb_swap, ← mul_assoc, hs, one_mul]

theorem two_after (h : Fit K a b) {v ζ : ℂ} (hζ : -K < ζ.im) (hvζ : ζ.im < v.im) (hv : v.im < K) (x y : X3) :
    two W La P Q Lb s a b v ζ x y = s * W (lb La Q P Lb) (cf a (pt ζ y) (pt v x) b) := by
  rw [two, ext, if_pos (cf_tube h hζ hvζ hv y x)]

/-- The times and points where `two` is continuous. -/
def dom (K : ℝ) : Set (ℂ × ℂ × X3 × X3) := {p | |p.1.im| < K ∧ |p.2.1.im| < K ∧ (p.1.im ≠ p.2.1.im ∨ |p.1.re - p.2.1.re| < r3 (p.2.2.1 - p.2.2.2))}

/-- **`two` is continuous**, also where the times have the same imaginary part, if the points are spacelike to each other. The fixed points on the right may move. -/
theorem two_continuous {S : Schwinger} {G : Points} {o : Ops} (ax : Axioms S G o) (dW : ∀ V, DifferentiableOn ℂ (W V) (tube _))
    (hW : ∀ V (x : Fin (k + (m + 1 + 1)) → E4), (∀ i j, i < j → x i 0 < x j 0) → W V (euclid x) = G _ x V) (st : Statistics o Q P s)
    {Y : Type*} [TopologicalSpace Y] {R : Set Y} {v ζ : Y → ℂ} {x y : Y → X3} {c : Y → Fin m → Fin 4 → ℂ} (cv : Continuous v) (cζ : Continuous ζ)
    (cx : Continuous x) (cy : Continuous y) (cc : Continuous c) (fit : ∀ r ∈ R, Fit K a (c r)) (hR : ∀ r ∈ R, (v r, ζ r, x r, y r) ∈ dom K) :
    ContinuousOn (fun r => two W La P Q Lb s a (c r) (v r) (ζ r) (x r) (y r)) R := by
  refine continuousOn_const.mul ((ext_continuous (adj k m) ax dW hW (V := lb La Q P Lb) (s := s) (by rw [lb_i, lb_j]; exact st)).comp
    (cf_continuous (pt_continuous cζ cy) (pt_continuous cv cx) cc).continuousOn fun r hr => ?_)
  obtain ⟨h1, h2, h3⟩ := hR r hr
  obtain ⟨v1, v2⟩ := abs_lt.1 h1
  obtain ⟨z1, z2⟩ := abs_lt.1 h2
  rcases lt_trichotomy (v r).im (ζ r).im with l | l | l
  · refine .inr (.inl ?_)
    rw [cf_swap]; exact cf_tube (fit r hr) v1 l z2 _ _
  · exact .inr (.inr (cf_wedge (fit r hr) v1 l z2 (h3.resolve_left fun n => n l)))
  · exact .inl (cf_tube (fit r hr) z1 l v2 _ _)

end WardReal
