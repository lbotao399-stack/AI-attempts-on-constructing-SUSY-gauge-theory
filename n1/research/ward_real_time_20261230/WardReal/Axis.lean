import WardReal.Kern

/-! # Imaginary times

At imaginary times the function `two` is the Euclidean correlation function, for both orders of the current and the field. -/

noncomputable section

open scoped Topology ContDiff SchwartzMap
open MeasureTheory Filter Set Function Complex GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Recon Recon.Wedge
open Recon.Density (ins)
open RealFlux (X3 Pt e4)

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace WardReal

variable {k m : ℕ}

theorem above_left (c : Fin k) : (Wedge.pi k m).succAbove (Fin.castAdd (m + 1) c) = Fin.castAdd (m + 1 + 1) c := by
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · simp [Fin.lt_def, Wedge.pi]

theorem above_right (c : Fin (m + 1)) : (Wedge.pi k m).succAbove (Fin.natAdd k c) = Fin.natAdd k c.succ := by
  rw [Fin.succAbove_of_le_castSucc]
  · rfl
  · simp [Fin.le_def, Wedge.pi]

/-- The tuple as an insertion of the current. -/
theorem lb_ins {A : Type*} (a : Fin k → A) (p q : A) (b : Fin m → A) :
    lb a p q b = (Wedge.pi k m).insertNth (α := fun _ => A) p (Fin.append a (Fin.cons q b : Fin (m + 1) → A)) := by
  rw [Fin.eq_insertNth_iff]
  refine ⟨lb_i a p q b, funext fun c => ?_⟩
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c
  · simp only [Fin.removeNth, above_left, lb, Fin.append_left]
  · simp only [Fin.removeNth, above_right, lb, Fin.append_right, Fin.cons_succ]

variable {aE : Fin k → E4} {bE : Fin m → E4} {R : ℝ}

theorem euclid_lb (τ σ : ℝ) (x y : X3) :
    euclid (lb aE (e4 (τ, x)) (e4 (σ, y)) bE) = cf (euclid aE) (pt (τ * I) x) (pt (σ * I) y) (euclid bE) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · funext μ
    simp only [euclid, lb, cf, Fin.append_left]
  · refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l
    · funext μ
      refine Fin.cases ?_ (fun j => ?_) μ <;> simp [euclid, lb, cf, pt, Fin.succ_ne_zero]
    · funext μ
      refine Fin.cases ?_ (fun j => ?_) μ <;> simp [euclid, lb, cf, pt, Fin.succ_ne_zero]
    · funext μ
      simp only [euclid, lb, cf, Fin.append_right, Fin.cons_succ]

theorem inj_of_order {n : ℕ} {x : Fin n → E4} (hx : ∀ i j, i < j → x i 0 < x j 0) : Injective x := fun a b e => by
  by_contra n
  rcases lt_or_gt_of_ne n with l | l
  · exact (hx _ _ l).ne (by rw [e])
  · exact (hx _ _ l).ne (by rw [e])

section fit
variable (fit : Fit R (euclid aE) (euclid bE))
include fit

/-- All points are in order. -/
theorem fit_order {τ σ : ℝ} (h1 : -R < τ) (h2 : τ < σ) (h3 : σ < R) (x y : X3) :
    ∀ i j, i < j → lb aE (e4 (τ, x)) (e4 (σ, y)) bE i 0 < lb aE (e4 (τ, x)) (e4 (σ, y)) bE j 0 :=
  ordered (by rw [euclid_lb]; exact cf_tube fit (by simpa using h1) (by simpa using h2) (by simpa using h3) x y)

/-- The fixed points without the current. -/
theorem rest_injective {σ : ℝ} (h1 : -R < σ) (h3 : σ < R) (y : X3) : Injective (Fin.append aE (Fin.cons (e4 (σ, y)) bE : Fin (m + 1) → E4)) := by
  have a := inj_of_order (fit_order fit (τ := (-R + σ) / 2) (by linarith) (by linarith) h3 0 y)
  rw [lb_ins] at a
  have b := a.comp (Fin.succAbove_right_injective (p := Wedge.pi k m))
  convert b using 1
  funext c
  exact (Fin.insertNth_apply_succAbove (α := fun _ => E4) (Wedge.pi k m) _ _ c).symm

/-- The points of the strip are away from the other fixed points. -/
theorem rest_away {σ : ℝ} (y : X3) (c : Fin (k + (m + 1))) (hc : c ≠ Fin.natAdd k 0) (p : Pt) (hp : |p.1| < R) :
    e4 p ≠ Fin.append aE (Fin.cons (e4 (σ, y)) bE : Fin (m + 1) → E4) c := by
  obtain ⟨p1, p2⟩ := abs_lt.1 hp
  revert hc
  refine Fin.addCases (fun c _ => ?_) (fun c => Fin.cases (fun h => absurd rfl h) (fun c _ => ?_) c) c
  · have := fit_order fit p1 (show p.1 < (p.1 + R) / 2 by linarith) (by linarith) p.2 0 (Fin.castAdd _ c) (Wedge.pi k m) (by simp [Fin.lt_def, Wedge.pi])
    rw [lb_i] at this
    simp only [lb, Fin.append_left] at this ⊢
    exact fun e => by rw [← e] at this; exact lt_irrefl _ this
  · have := fit_order fit (show -R < (p.1 - R) / 2 by linarith) (by linarith) p2 0 p.2 (pj k m) (Fin.natAdd k c.succ.succ) (by
      simp [Fin.lt_def, pj])
    rw [lb_j] at this
    simp only [lb, Fin.append_right, Fin.cons_succ] at this ⊢
    exact fun e => by rw [← e] at this; exact lt_irrefl _ this

end fit

/-! ## Both orders -/

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {La : Fin k → Label} {Lb : Fin m → Label} {P Q : Label} {s : ℂ}

theorem sign_sq (st : Statistics o Q P s) : s * s = 1 := by
  rcases st with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num

/-- The tube function at ordered Euclidean points. -/
theorem value_read (B : Built S G o M) {n : ℕ} (V : Fin n → Label) {x : Fin n → E4} (hx : ∀ i j, i < j → x i 0 < x j 0) :
    M.W n V (euclid x) = kernelOf G M B.onto n x fun j => M.read (V j) := by
  rw [B.value n V x hx, kernel_read B (inj_of_order hx)]

theorem read_lb (a : Fin k → Label) (p q : Label) (b : Fin m → Label) :
    (fun j => M.read (lb a p q b j)) = lb (fun j => M.read (a j)) (M.read p) (M.read q) fun j => M.read (b j) := by
  funext l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · simp only [lb, Fin.append_left]
  · refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun l => ?_) l) l <;> simp [lb]

/-- **At imaginary times `two` is the Euclidean function.** -/
theorem two_axis (ax : Axioms S G o) (B : Built S G o M) (st : Statistics o Q P s) (fit : Fit R (euclid aE) (euclid bE)) {τ σ : ℝ} (h1 : |τ| < R)
    (h2 : |σ| < R) (ne : τ ≠ σ) (x y : X3) :
    two (M.W _) La P Q Lb s (euclid aE) (euclid bE) (τ * I) (σ * I) x y =
      kernelOf G M B.onto _ (lb aE (e4 (τ, x)) (e4 (σ, y)) bE) (lb (fun j => M.read (La j)) (M.read P) (M.read Q) fun j => M.read (Lb j)) := by
  obtain ⟨t1, t2⟩ := abs_lt.1 h1
  obtain ⟨s1, s2⟩ := abs_lt.1 h2
  rcases lt_or_gt_of_ne ne with l | l
  · rw [two_before fit (sign_sq st) (by simpa using t1) (by simpa using l) (by simpa using s2), ← euclid_lb,
      value_read B _ (fit_order fit t1 l s2 x y), read_lb]
  · rw [two_after fit (by simpa using s1) (by simpa using l) (by simpa using t2), ← euclid_lb,
      value_read B _ (fit_order fit s1 l t2 y x), read_lb]
    have cl := clauses ax.points ax.trans ax.rot ax.der B
    have inj := inj_of_order (fit_order fit s1 l t2 y x)
    have pr (V : Label) : M.T.par (M.read V) = M.read (o.par V) := par_read B V
    have sw1 := lb_swap aE (e4 (σ, y)) (e4 (τ, x)) bE
    have sw2 := lb_swap (fun j => M.read (La j)) (M.read Q) (M.read P) fun j => M.read (Lb j)
    rcases st with ⟨hQ, rfl⟩ | ⟨hQ, hP, rfl⟩
    · have := cl.even _ (Wedge.pi k m) (pj k m) (adj k m) (lb (fun j => M.read (La j)) (M.read Q) (M.read P) fun j => M.read (Lb j)) _ inj
        (by rw [lb_i, pr, hQ])
      rw [sw1, sw2] at this
      rw [this, one_mul]
    · have := cl.odd _ (Wedge.pi k m) (pj k m) (adj k m) (lb (fun j => M.read (La j)) (M.read Q) (M.read P) fun j => M.read (Lb j)) _ inj
        (by rw [lb_i, pr, hQ, map_neg]) (by rw [lb_j, pr, hP, map_neg])
      rw [sw1, sw2] at this
      rw [this]; ring

/-- The same with the kernel of the current. -/
theorem two_kern (ax : Axioms S G o) (B : Built S G o M) {P : Fin 4 → Label} (st : ∀ μ, Statistics o Q (P μ) s) (fit : Fit R (euclid aE) (euclid bE))
    {τ σ : ℝ} (h1 : |τ| < R) (h2 : |σ| < R) (ne : τ ≠ σ) (x y : X3) (μ : Fin 4) :
    two (M.W _) La (P μ) Q Lb s (euclid aE) (euclid bE) (τ * I) (σ * I) x y =
      kern (kernelOf G M B.onto) (fun μ => M.read (P μ)) (Wedge.pi k m)
        (Fin.append (fun j => M.read (La j)) (Fin.cons (M.read Q) (fun j => M.read (Lb j)) : Fin (m + 1) → M.T.L))
        (Fin.append aE (Fin.cons (e4 (σ, y)) bE : Fin (m + 1) → E4)) μ (τ, x) := by
  rw [two_axis ax B (st μ) fit h1 h2 ne, lb_ins, lb_ins]
  rfl

end WardReal
