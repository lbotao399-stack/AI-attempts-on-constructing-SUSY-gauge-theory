import XuGap.Sprint23LocalizedResponse
import XuGap.Sprint23TwoInsertions
import XuGap.Sprint23RootToHit

/-! The separated two-occurrence estimate for a regular intersection gas.
Only the unmarked activities must be small. A scalar distance function is
enough: the proof uses no translation covariance, no system size, and no
already connected estimate. -/
noncomputable section
namespace XuGap.Sprint23
open Finset
variable {I V R : Type*} [DecidableEq V] [NormedCommRing R]
variable {X : I → Finset V} {A : Finset I} {u d : ℝ}
variable [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R]

theorem local_covariance (hu : 0 < u) (hu' : u ≤ 1) (hx : ∀ i ∈ A, (X i).Nonempty)
    (m : I → ℝ) (f : V → ℝ) (hm : ∀ i, 0 ≤ m i) (hf : ∀ x, 0 ≤ f x)
    (hprop : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, f y ≤ f x*m i)
    (a q : I → R) (ha : ∀ x, budget X u a (hits X A x) ≤ u/16)
    (ht : ∀ x, tilted X u m a (hits X A x) ≤ u/8)
    (hd : 0 ≤ d) (hq : ∀ x, budget X u q (hits X A x) ≤ d)
    (hl : ∀ x, budget X u q (hits X A x) ≤ d * f x)
    (D : Finset V) {e : ℝ} (he : 0 ≤ e) (hcap : ∀ x ∈ D, f x ≤ e) :
    ‖covariance X a q A D‖ ≤ e * (1+2*u)^D.card * d / (u/16) := by
  have ia := (regular_unit D hu.le hu' hx a (fun x => (ha x).trans (by linarith))).1
  have hc (x : V) : budget X u (constantPart a) (hits X A x) ≤ u/16 := by
    simpa [budget,constantPart] using ha x
  have hm' (x : V) : tilted X u m (constantPart a) (hits X A x) ≤ u/8 := by
    simpa [tilted,constantPart] using ht x
  have eq (x : V) : budget X u (linearPart q) (hits X A x) = budget X u q (hits X A x) := by
    simp [budget,linearPart]
  refine undo_radius hd (by positivity) (by positivity) ?_
  intro t ht' htd
  have hb (x : V) :
      budget X u (constantPart a + t • linearPart q) (hits X A x) ≤ u/8 := by
    refine (budget_add _ _ hu.le _ _).trans ?_
    rw [budget_scale _ _ ht'.le, eq x]
    have htq := (mul_le_mul_of_nonneg_left (hq x) ht'.le).trans htd
    linarith [hc x]
  have hdif (x : V) :
      budget X u (constantPart a + t • linearPart q - constantPart a) (hits X A x) ≤ f x*u/8 := by
    rw [add_sub_cancel_left, budget_scale _ _ ht'.le, eq x]
    refine (mul_le_mul_of_nonneg_left (hl x) ht'.le).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right htd (hf x)).trans (by nlinarith [hf x])
  have h := (localized hu.le hu' hx hm hf hprop hb
    (fun x => (hc x).trans (by linarith)) hm' hdif D e he hcap).2.2
  have ic := (regular_unit D hu.le hu' hx _ (fun x => (hc x).trans (by linarith))).1
  have hs := mixed_scale X A D [] (by simp) (constantPart a) (linearPart q) ic (fresh_linear q) t
  change _ = t • mixed X A D [linearPart q] (constantPart a) at hs
  rw [mixed_covariance _ _ _ _ _ ia] at hs
  simp only [mixed] at hs
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos ht', TrivSqZeroExt.norm_inr] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) he)

omit [NormedAlgebra ℝ R] [NormOneClass R] [CompleteSpace R] in
theorem tilted_controls (hu : 0 ≤ u) (m : I → ℝ) (a : I → R) (x : V)
    {z : ℝ} (h : ∀ i ∈ A, x ∈ X i → a i ≠ 0 → 1 ≤ z*m i) :
    budget X u a (hits X A x) ≤ z * tilted X u m a (hits X A x) := by
  unfold budget tilted
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  by_cases hi' : a i = 0
  · simp [hi']
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  have ht := mul_le_mul_of_nonneg_right (h i hi hx hi')
    (show 0 ≤ ‖a i‖ * (1+2*u)^(X i).card by positivity)
  rw [one_mul] at ht
  exact ht.trans_eq (by ring)

theorem separated_insertion (hu : 0 < u) (hu' : u ≤ 1)
    (hx : ∀ i ∈ A, (X i).Nonempty) (r : V → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hdiam : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, r x - r y ≤ w i)
    (a q : I → R)
    (ht : ∀ x, tilted X u (fun i => Real.exp (w i)) a (hits X A x) ≤ u/16)
    (hd : 0 ≤ d) (hq : ∀ x, tilted X u (fun i => Real.exp (w i)) q (hits X A x) ≤ d)
    (hsrc : ∀ i ∈ A, q i ≠ 0 → ∀ x ∈ X i, r x ≤ w i)
    (D : Finset V) (s : ℝ) (hsep : ∀ x ∈ D, s ≤ r x) :
    ‖covariance X a q A D‖ ≤ Real.exp (-s) * (1+2*u)^D.card * d / (u/16) := by
  let m := fun i => Real.exp (w i)
  let f := fun x => Real.exp (-r x)
  have le (b : I → R) (x : V) : budget X u b (hits X A x) ≤ tilted X u m b (hits X A x) := by
    simpa only [one_mul] using tilted_controls (X := X) (A := A) hu.le m b x
      (z := 1) (fun i _ _ _ => by rw [one_mul]; exact Real.one_le_exp (hw i))
  refine local_covariance hu hu' hx m f (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) ?_ a q (fun x => (le a x).trans (ht x))
    (fun x => (ht x).trans (by linarith)) hd (fun x => (le q x).trans (hq x)) ?_
    D (Real.exp_pos _).le (fun x hx' => Real.exp_le_exp.mpr (neg_le_neg (hsep x hx')))
  · intro i hi x hxi y hyi
    unfold f m
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [hdiam i hi x hxi y hyi]
  · intro x
    rw [mul_comm d]
    refine le_trans (tilted_controls hu.le m q x (z := f x) ?_)
      (mul_le_mul_of_nonneg_left (hq x) (Real.exp_pos _).le)
    intro i hi hxi hi'
    unfold f m
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith [hsrc i hi hi' x hxi])

end XuGap.Sprint23
#print axioms XuGap.Sprint23.local_covariance
#print axioms XuGap.Sprint23.tilted_controls
#print axioms XuGap.Sprint23.separated_insertion
