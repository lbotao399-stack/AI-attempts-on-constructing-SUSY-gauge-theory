import WardReal.Axis
import WardReal.Strip

/-! # The charge at complex times

`wt` is the integral of the function `two` over the space points of the current, with a weight. It is holomorphic in the two times as long as their imaginary
parts have a fixed order, and continuous also where this order changes, if the weight lives at spacelike points. The charge before and after the field and the
flux through the sides satisfy the hypotheses `Charge` of `Strip.lean`. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge
open RealFlux (X3 Pt e4 e4L r3 holo_integral integral_on)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

/-! ## Integrals over a compact set -/

theorem cont_integral {Y : Type*} [TopologicalSpace Y] {D : Set Y} {A : Set X3} (hA : IsCompact A) {f : Y → X3 → ℂ}
    (hf : ContinuousOn (uncurry f) (D ×ˢ A)) : ContinuousOn (fun r => ∫ x in A, f r x) D := by
  let μ : Measure A := Measure.comap (↑) (volume : Measure X3)
  have fin : IsFiniteMeasure μ := ⟨by
    rw [(MeasurableEmbedding.subtype_coe hA.measurableSet).comap_apply, image_univ, Subtype.range_coe]; exact hA.measure_lt_top⟩
  have cA : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have h : ContinuousOn (fun r => ∫ x : A, f r x ∂μ) D := by
    refine continuousOn_integral_of_compact_support (k := univ) isCompact_univ (f := fun r (x : A) => f r x) ?_ fun p x _ hx => absurd (mem_univ x) hx
    exact hf.comp (f := fun p : Y × A => (p.1, (p.2 : X3))) (by fun_prop) fun p hp => ⟨hp.1, p.2.2⟩
  refine h.congr fun r _ => ?_
  exact (integral_subtype_comap hA.measurableSet (f r)).symm

variable {k m : ℕ}

/-- The integral over the space points of the current. -/
def wt (W : (Fin (k + (m + 1 + 1)) → Label) → (Fin (k + (m + 1 + 1)) → Fin 4 → ℂ) → ℂ) (La : Fin k → Label) (P Q : Label) (Lb : Fin m → Label) (s : ℂ)
    (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) (A : Set X3) (g : X3 → ℂ) (v ζ : ℂ) (y : X3) : ℂ :=
  ∫ x in A, two W La P Q Lb s a b v ζ x y * g x

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {La : Fin k → Label} {Lb : Fin m → Label} {P Q : Label} {s : ℂ} {R : ℝ}
  {a : Fin k → Fin 4 → ℂ} {b : Fin m → Fin 4 → ℂ} {A : Set X3} {g : X3 → ℂ}

/-- `wt` is continuous. -/
theorem wt_cont (ax : Axioms S G o) (B : Built S G o M) (st : Statistics o Q P s) (hA : IsCompact A) (hg : Continuous g)
    {Y : Type*} [TopologicalSpace Y] {D : Set Y} {v ζ : Y → ℂ} {y : Y → X3} {c : Y → Fin m → Fin 4 → ℂ} (cv : Continuous v) (cζ : Continuous ζ)
    (cy : Continuous y) (cc : Continuous c) (fit : ∀ r ∈ D, Fit R a (c r)) (hD : ∀ r ∈ D, ∀ x ∈ A, (v r, ζ r, x, y r) ∈ dom R) :
    ContinuousOn (fun r => wt (M.W _) La P Q Lb s a (c r) A g (v r) (ζ r) (y r)) D := by
  refine cont_integral hA (f := fun r x => two (M.W _) La P Q Lb s a (c r) (v r) (ζ r) x (y r) * g x) ?_
  refine ContinuousOn.mul ?_ (hg.comp continuous_snd).continuousOn
  exact two_continuous ax (fun V => (B.continues _ V).1) (fun V x hx => B.value _ V x hx) st (Y := Y × X3) (R := D ×ˢ A) (v := fun p => v p.1)
    (ζ := fun p => ζ p.1) (x := fun p => p.2) (y := fun p => y p.1) (c := fun p => c p.1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun p hp => fit p.1 hp.1) fun p hp => hD p.1 hp.1 p.2 hp.2

/-- The order of the two imaginary parts is fixed. -/
def Sided (R : ℝ) (Z : Set (ℝ × ℝ)) : Prop := (∀ q ∈ Z, -R < q.1 ∧ q.1 < q.2 ∧ q.2 < R) ∨ ∀ q ∈ Z, -R < q.2 ∧ q.2 < q.1 ∧ q.1 < R

theorem Sided.dom {Z : Set (ℝ × ℝ)} (h : Sided R Z) {v ζ : ℂ} (hv : (v.im, ζ.im) ∈ Z) (x y : X3) : (v, ζ, x, y) ∈ dom R := by
  rcases h with h | h
  · obtain ⟨h1, h2, h3⟩ := h _ hv
    simp only at h1 h2 h3
    exact ⟨abs_lt.2 ⟨h1, by linarith⟩, abs_lt.2 ⟨by linarith, h3⟩, .inl h2.ne⟩
  · obtain ⟨h1, h2, h3⟩ := h _ hv
    simp only at h1 h2 h3
    exact ⟨abs_lt.2 ⟨by linarith, h3⟩, abs_lt.2 ⟨h1, by linarith⟩, .inl h2.ne'⟩

/-- `wt` is holomorphic along every curve of times with a fixed order. -/
theorem wt_holo (ax : Axioms S G o) (B : Built S G o M) (st : Statistics o Q P s) (fit : Fit R a b) (hA : IsCompact A) (hg : Continuous g)
    {Z : Set (ℝ × ℝ)} (hZ : Sided R Z) {U : Set ℂ} (oU : IsOpen U) {v ζ : ℂ → ℂ} (dv : Differentiable ℂ v) (dζ : Differentiable ℂ ζ)
    (hU : ∀ u ∈ U, ((v u).im, (ζ u).im) ∈ Z) (y : X3) : DifferentiableOn ℂ (fun u => wt (M.W _) La P Q Lb s a b A g (v u) (ζ u) y) U := by
  have cv := dv.continuous
  have cζ := dζ.continuous
  refine holo_integral oU hA volume (Φ := fun u x => two (M.W _) La P Q Lb s a b (v u) (ζ u) x y * g x) ?_ fun x _ => ?_
  · refine ContinuousOn.mul ?_ (hg.comp continuous_snd).continuousOn
    exact two_continuous ax (fun V => (B.continues _ V).1) (fun V x hx => B.value _ V x hx) st (Y := ℂ × X3) (R := U ×ˢ A) (v := fun p => v p.1)
      (ζ := fun p => ζ p.1) (x := fun p => p.2) (y := fun _ => y) (c := fun _ => b) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (fun _ _ => fit) fun p hp => hZ.dom (hU p.1 hp.1) _ _
  · refine DifferentiableOn.mul_const ?_ _
    rcases hZ with h | h
    · refine DifferentiableOn.congr (f := fun u => M.W _ (lb La P Q Lb) (cf a (pt (v u) x) (pt (ζ u) y) b)) ?_ fun u hu => ?_
      · exact (B.continues _ _).1.comp (cf_differentiable (pt_differentiable dv x) (pt_differentiable dζ y)).differentiableOn fun u hu =>
          cf_tube fit (h _ (hU u hu)).1 (h _ (hU u hu)).2.1 (h _ (hU u hu)).2.2 x y
      · exact two_before fit (sign_sq st) (h _ (hU u hu)).1 (h _ (hU u hu)).2.1 (h _ (hU u hu)).2.2 x y
    · refine DifferentiableOn.congr (f := fun u => s * M.W _ (lb La Q P Lb) (cf a (pt (ζ u) y) (pt (v u) x) b)) ?_ fun u hu => ?_
      · exact ((B.continues _ _).1.comp (cf_differentiable (pt_differentiable dζ y) (pt_differentiable dv x)).differentiableOn fun u hu =>
          cf_tube fit (h _ (hU u hu)).1 (h _ (hU u hu)).2.1 (h _ (hU u hu)).2.2 y x).const_mul _
      · exact two_after fit (h _ (hU u hu)).1 (h _ (hU u hu)).2.1 (h _ (hU u hu)).2.2 x y

/-! ## The charge and the flux through the sides -/

/-- The charge with the cutoff function `χ`. -/
def chg (W : (Fin (k + (m + 1 + 1)) → Label) → (Fin (k + (m + 1 + 1)) → Fin 4 → ℂ) → ℂ) (La : Fin k → Label) (P : Fin 4 → Label) (Q : Label)
    (Lb : Fin m → Label) (s : ℂ) (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) (χ : X3 → ℂ) (v ζ : ℂ) (y : X3) : ℂ :=
  wt W La (P 0) Q Lb s a b (tsupport χ) χ v ζ y

/-- The derivative of the charge in the time of the current. The set `A` contains the points where `χ` changes. -/
def sid (W : (Fin (k + (m + 1 + 1)) → Label) → (Fin (k + (m + 1 + 1)) → Fin 4 → ℂ) → ℂ) (La : Fin k → Label) (P : Fin 4 → Label) (Q : Label)
    (Lb : Fin m → Label) (s : ℂ) (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) (A : Set X3) (χ : X3 → ℂ) (v ζ : ℂ) (y : X3) : ℂ :=
  -I * ∑ l : Fin 3, wt W La (P l.succ) Q Lb s a b A (fun x => fderiv ℝ χ x (Pi.single l 1)) v ζ y

/-- The function with the field `Q'` at `(ζ, y)` and without the current. -/
def one (W : (Fin (k + (m + 1)) → Label) → (Fin (k + (m + 1)) → Fin 4 → ℂ) → ℂ) (La : Fin k → Label) (Q' : Label) (Lb : Fin m → Label)
    (a : Fin k → Fin 4 → ℂ) (b : Fin m → Fin 4 → ℂ) (ζ : ℂ) (y : X3) : ℂ :=
  W (Fin.append La (Fin.cons Q' Lb)) (Fin.append a (Fin.cons (pt ζ y) b))

theorem one_tube (fit : Fit R a b) {ζ : ℂ} (h1 : -R < ζ.im) (h2 : ζ.im < R) (y : X3) :
    (Fin.append a (Fin.cons (pt ζ y) b : Fin (m + 1) → Fin 4 → ℂ)) ∈ tube (k + (m + 1)) := by
  rw [mem_tube]
  intro c d cd
  rcases nb_append c d cd with ⟨c, d, rfl, rfl, e⟩ | ⟨c, d, rfl, rfl, hc, hd⟩ | ⟨c, d, rfl, rfl, e⟩
  · simpa only [Fin.append_left] using fit.left c d e
  · obtain rfl : d = 0 := Fin.ext hd
    simpa only [Fin.append_left, Fin.append_right, Fin.cons_zero] using fit.low c hc ζ y h1
  · simp only [Fin.append_right]
    rcases nb_cons c d (by simpa using e) with ⟨d, rfl, rfl, hb⟩ | ⟨c, d, rfl, rfl, e⟩
    · simpa only [Fin.cons_succ, Fin.cons_zero] using fit.high d hb ζ y h2
    · simpa only [Fin.cons_succ] using fit.right c d (by simpa using e)

theorem one_differentiable (p : ℂ → Fin 4 → ℂ) (hp : Differentiable ℂ p) :
    Differentiable ℂ fun z => (Fin.append a (Fin.cons (p z) b : Fin (m + 1) → Fin 4 → ℂ)) := by
  refine differentiable_pi.2 fun l => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [Fin.append_left]; exact differentiable_const _
  · simp only [Fin.append_right]
    refine Fin.cases ?_ (fun l => ?_) l
    · simpa using hp
    · simp

end WardReal
