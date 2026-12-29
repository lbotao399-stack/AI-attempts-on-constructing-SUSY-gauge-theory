import XuGap.Sprint10APSeam
import XuGap.Sprint10TwistCancellation
import Mathlib.Topology.Instances.Matrix

/-!
The Wilson term in the moving direction, the convergent binomial
polarity and an arbitrary finite spectral polynomial. The other three
directions preserve the chosen coordinate and are collected in R.
-/

noncomputable section
namespace XuGap.Sprint10
open Filter Topology
open scoped Real

variable {ι : Type*} {n : ℕ} {x : ι → Fin n} {A B C D : Matrix ι ι ℂ}

theorem wraps.sub (ha : wraps x A B) (hc : wraps x C D) : wraps x (A-C) (B-D) := by
  intro i j
  simp only [Matrix.sub_apply, mul_sub, sub_mul, ha i j, hc i j]

theorem wraps.sum {κ : Type*} (s : Finset κ) {U V : κ → Matrix ι ι ℂ}
    (h : ∀ k ∈ s, wraps x (U k) (V k)) :
    wraps x (∑ k ∈ s, U k) (∑ k ∈ s, V k) := by
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk => h k hk i j

theorem wraps.series {U V : ℕ → Matrix ι ι ℂ} (hu : HasSum U A) (hv : HasSum V B)
    (h : ∀ k, wraps x (U k) (V k)) : wraps x A B := by
  intro i j
  have hl : Continuous (fun M : Matrix ι ι ℂ => phase (x i) * M i j) :=
    continuous_const.mul (continuous_id.matrix_elem i j)
  have hr : Continuous (fun M : Matrix ι ι ℂ => M i j * phase (x j)) :=
    (continuous_id.matrix_elem i j).mul continuous_const
  have he : (fun s : Finset ℕ => phase (x i) * (∑ k ∈ s, V k) i j) =
      (fun s : Finset ℕ => (∑ k ∈ s, U k) i j * phase (x j)) :=
    funext fun s => wraps.sum s (fun k _ => h k) i j
  apply tendsto_nhds_unique (hl.continuousAt.tendsto.comp hv)
  simpa only [Function.comp_def, he] using hr.continuousAt.tendsto.comp hu

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem wraps.unit (x : ι → Fin n) : wraps x (1 : Matrix ι ι ℂ) 1 := by
  apply fixed_wrap
  intro i j h
  by_cases he : i = j
  · rw [he]
  · simp [Matrix.one_apply, he] at h

theorem wraps.pow (ha : wraps x A B) (k : ℕ) : wraps x (A^k) (B^k) := by
  induction k with
  | zero => simpa using wraps.unit x
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul ha

def axisWilson (G R γ T : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  G * (R + (1 - (1 / 2 : ℂ) • (T + star T) + γ * ((1 / 2 : ℂ) • (T - star T))))

def seriesTerm (b : ℕ → ℂ) (H : Matrix ι ι ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  b k • ((1 : Matrix ι ι ℂ) - (1 / 256 : ℂ) • H^2)^k

def signedD (G H S : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 / 2 : ℂ) • (G + ((1 / 16 : ℂ) • H) * S)

def probePoly (p : ℕ → ℂ) (m : ℕ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range m, p k • A^k

theorem axis_wrap {G R γ T T' : Matrix ι ι ℂ}
    (hg : wraps x G G) (hr : wraps x R R) (hγ : wraps x γ γ) (ht : wraps x T T') :
    wraps x (axisWilson G R γ T) (axisWilson G R γ T') :=
  hg.mul (hr.add (((wraps.unit x).sub ((ht.add ht.adjoint).smul _)).add
    (hγ.mul ((ht.sub ht.adjoint).smul _))))

theorem signedD_wrap (b : ℕ → ℂ) {G H K S V : Matrix ι ι ℂ}
    (hg : wraps x G G) (hh : wraps x H K)
    (hs : HasSum (seriesTerm b H) S) (hv : HasSum (seriesTerm b K) V) :
    wraps x (signedD G H S) (signedD G K V) := by
  have he := wraps.series hs hv (fun k =>
    (((wraps.unit x).sub ((hh.pow 2).smul (1 / 256 : ℂ))).pow k).smul (b k))
  exact (hg.add ((hh.smul _).mul he)).smul _

theorem probe_wrap (p : ℕ → ℂ) (m : ℕ) (ha : wraps x A B) :
    wraps x (probePoly p m A) (probePoly p m B) :=
  wraps.sum _ fun k _ => (ha.pow k).smul _

/-- Polynomial coefficients may be chosen separately for each pair of
endpoints, e.g. interpolation on the union of the two finite spectra. -/
theorem wilson_probe_period (x : ι → Fin n) (G R γ T Q : Matrix ι ι ℂ)
    (b : ℕ → ℂ) (S K : ℝ → Matrix ι ι ℂ)
    (hg : wraps x G G) (hr : wraps x R R) (hγ : wraps x γ γ)
    (hq : ∀ i j, Q i j ≠ 0 → x i = x j)
    (ht : ∀ i j, T i j ≠ 0 →
      (x j).val = (x i).val + 1 ∨ ((x i).val + 1 = n ∧ (x j).val = 0))
    (hs : ∀ t, HasSum (seriesTerm b (axisWilson G R γ (apForward x T t))) (S t))
    (hk : ∀ t, ∃ (m : ℕ) (p : ℕ → ℂ), ∀ u ∈ ({t, t + 2 * π} : Set ℝ),
      K u = probePoly p m (signedD G (axisWilson G R γ (apForward x T u)) (S u))) :
    Function.Periodic (fun t => (Q * K t).trace.re / 4) (2 * π) := by
  apply inserted_period x Q hq K
  intro t
  obtain ⟨m, p, hp⟩ := hk t
  rw [hp t (by simp), hp (t + 2 * π) (by simp)]
  exact probe_wrap p m (signedD_wrap b hg (axis_wrap hg hr hγ (forward_wrap x T t ht))
    (hs t) (hs _))

omit [DecidableEq ι] in
/-- A fixed on-site probe needs no momentum-space smoothness.
All derivatives refer to the scalar auxiliary twist, never to an
independently postulated sector of physical gauge fields. -/
theorem inserted_response (x : ι → Fin n) (Q : Matrix ι ι ℂ)
    (hq : ∀ i j, Q i j ≠ 0 → x i = x j) (K : ℝ → Matrix ι ι ℂ)
    (hk : ∀ t, wraps x (K t) (K (t + 2 * π)))
    (k : ℕ) (F : ℕ → ℝ → ℝ) (M : ℝ)
    (hf : F 0 = fun t => (Q * K t).trace.re / 4)
    (hd : ∀ j ≤ k, ∀ y, HasDerivAt (F j) (F (j + 1) y) y)
    (hm : ∀ y, |F (k + 1) y| ≤ M) (t : ℝ) :
    |F 1 t| ≤ π ^ k * M := by
  have hp : Function.Periodic (F 0) (2 * π) := by
    rw [hf]
    exact inserted_period x Q hq K hk
  have h := twist_cancellation k F _ M (by positivity) hp hd hm t
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  exact h

end XuGap.Sprint10
#print axioms XuGap.Sprint10.wraps.sub
#print axioms XuGap.Sprint10.wraps.sum
#print axioms XuGap.Sprint10.wraps.series
#print axioms XuGap.Sprint10.wraps.unit
#print axioms XuGap.Sprint10.wraps.pow
#print axioms XuGap.Sprint10.axis_wrap
#print axioms XuGap.Sprint10.signedD_wrap
#print axioms XuGap.Sprint10.probe_wrap
#print axioms XuGap.Sprint10.wilson_probe_period
#print axioms XuGap.Sprint10.inserted_response
