import PhysicalSector.Typical
import LatticeDag.XiSymmetry

/-! One diagonal for the two mass prescriptions and the marked pair. The iterated limits are kept
separately. The four-field tests can vary with the diagonal index, while
the marked two-field test stays fixed. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeGap.Xi LatticeDag.Xi
open scoped Topology
namespace PhysicalSector

theorem simultaneous_rows {A A₀ : ℕ → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℂ}
    {a : ℕ → ℂ} {b z : ℂ} (ha : Tendsto a atTop (𝓝 z))
    (h : ∀ j, Tiny fun i N => A j i N - a j) (h₀ : ∀ j, Tiny fun i N => A₀ j i N - a j)
    (k : Tiny fun i N => B i N - b)
    {H : ℕ → ℕ → Prop} (ok : ∀ᶠ i in atTop, ∀ᶠ N in atTop, H i N) :
    ∃ p c : ℕ → ℕ, StrictMono p ∧ StrictMono c ∧ (∀ j, H (p j) (c j)) ∧
      Tendsto (fun j => A j (p j) (c j)) atTop (𝓝 z) ∧
      Tendsto (fun j => A₀ j (p j) (c j)) atTop (𝓝 z) ∧
      Tendsto (fun j => B (p j) (c j)) atTop (𝓝 b) := by
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  have pos (j) : 0 < ε j := by unfold ε; positivity
  have both (j) : ∀ᶠ i in atTop, ∀ᶠ N in atTop, H i N ∧
      ‖A j i N - a j‖ < ε j ∧ ‖A₀ j i N - a j‖ < ε j ∧ ‖B i N - b‖ < ε j := by
    filter_upwards [ok, h j _ (pos j), h₀ j _ (pos j), k _ (pos j)] with i u v t w using u.and (v.and (t.and w))
  obtain ⟨p, mp, h₁⟩ := extraction_forall_of_eventually both
  obtain ⟨c, mc, h₂⟩ := extraction_forall_of_eventually h₁
  have x : Tendsto (fun j => A j (p j) (c j) - a j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (h₂ j).2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have x₀ : Tendsto (fun j => A₀ j (p j) (c j) - a j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (h₂ j).2.2.1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have y : Tendsto (fun j => B (p j) (c j) - b) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun j => (h₂ j).2.2.2.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨p, c, mp, mc, fun j => (h₂ j).1, ?_, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using x.add ha
  · simpa only [sub_add_cancel, zero_add] using x₀.add ha
  · simpa only [sub_add_cancel, zero_add] using y.add_const b

variable {tr : Trajectory} {R : Renormalization tr} {S : Schwinger} {v : Vacua}

theorem iterated_test (hs : LimitIs R S) (V : Fin 4 → Label)
    {f : Fin 4 → Test} (hf : Later f) {u : Fin 7 → E4} (hu : ∀ j, u j 0 = 0) :
    IterLim (fun i N => measured R i N V f u)
      (differences (shifts u) (fun y => S 4 V (moved f y)) 0) := by
  obtain ⟨box, lim⟩ := hs
  have sp := shifts_spatial hu
  have z : spatial 0 := fun _ => rfl
  have l t (ht : spatial t) := lim 4 V (moved f t) (moved_ordered hf.1 ht)
  exact ⟨fun i => differences (shifts u) (fun y => box i 4 V (moved f y)) 0,
    differences_box (f := fun i N y => R.corr i N V (moved f y))
      (g := fun i y => box i 4 V (moved f y)) sp z (fun t ht => (l t ht).1),
    differences_limit (f := fun i y => box i 4 V (moved f y))
      (g := fun y => S 4 V (moved f y)) sp z (fun t ht => (l t ht).2)⟩

theorem simultaneous_tests {tr₀ : Trajectory} {R₀ : Renormalization tr₀}
    (hs : LimitIs R S) (hs₀ : LimitIs R₀ S) (h : Signed v S)
    {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e)
    {B : ℕ → ℕ → ℂ} {b : ℂ} {c : ℝ}
    (k : Tiny fun i N => B (q i) (e N) - b)
    (low : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (B i N).re) :
    ∃ (p r : ℕ → ℕ) (V : ℕ → Fin 4 → Label) (f : ℕ → Fin 4 → Test) (u : ℕ → Fin 7 → E4),
      StrictMono p ∧ StrictMono r ∧ (∀ j, c ≤ (B (p j) (r j)).re) ∧
      Tendsto (fun j => B (p j) (r j)) atTop (𝓝 b) ∧
      (∀ j i, V j i ∈ Label.dim 6) ∧ (∀ j, Later (f j)) ∧ (∀ j i, u j i 0 = 0) ∧
      Tendsto (fun j => measured R (p j) (r j) (V j) (f j) (u j)) atTop (𝓝 signedValue) ∧
      Tendsto (fun j => measured R₀ (p j) (r j) (V j) (f j) (u j)) atTop (𝓝 signedValue) ∧
      ∀ᵐ l ∂v.μ, Tendsto (fun j => component v l (V j) (f j) (u j)) atTop (𝓝 signedValue) := by
  obtain ⟨V, f, u, hv, hf, hu, lim, full⟩ := h
  have ok : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (B (q i) (e N)).re :=
    (hq.tendsto_atTop.eventually low).mono fun _ hi => he.tendsto_atTop.eventually hi
  obtain ⟨p, r, mp, mr, hpr, a, a₀, t⟩ := simultaneous_rows
    (A := fun j i N => measured R (q i) (e N) (V j) (f j) (u j))
    (A₀ := fun j i N => measured R₀ (q i) (e N) (V j) (f j) (u j))
    (B := fun i N => B (q i) (e N)) lim
    (fun j => (tiny_of_iterLim (iterated_test hs _ (hf j) (hu j))).sub hq he)
    (fun j => (tiny_of_iterLim (iterated_test hs₀ _ (hf j) (hu j))).sub hq he) k ok
  exact ⟨q ∘ p, e ∘ r, V, f, u, hq.comp mp, he.comp mr, hpr, t, hv, hf, hu, a, a₀, full⟩

theorem signed_negative : signedValue.re < 0 := by
  have e : signedValue = (((-10695463 / 63375000 : ℝ) / Real.pi^8 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (by norm_num) (pow_pos Real.pi_pos _)

#print axioms PhysicalSector.simultaneous_rows
#print axioms PhysicalSector.iterated_test
#print axioms PhysicalSector.simultaneous_tests
#print axioms PhysicalSector.signed_negative
end PhysicalSector
