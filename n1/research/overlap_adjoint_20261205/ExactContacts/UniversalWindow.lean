import ExactContacts.CostedWindow

/-!
# All coupling-independent nonnegative source weights have a common type of estimate
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {a b : ℝ} {m : ℕ → ℕ} [∀ j, NeZero (m j)] {f : ℕ → ℝ → ℝ}
  {u r : ℕ → ℝ} (L : ∀ j, TiltLaw (m j) P)

theorem coarse_stable (q : a ≤ b) (k : 0 < c) (s : ∀ N, rises a b c (f N))
    (w : ∀ᶠ N in atTop, 1 ≤ f N a ∧ 0 ≤ u N ∧ u N ≤ 1)
    (j : Summable fun N => (u N)^2) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ᶠ N in atTop,
        (L N).Stable (f N x) (u N / (m N:ℝ)^2) ε := by
  have v : ∀ᶠ N in atTop, 0 ≤ u N / (m N:ℝ)^2 ∧ u N / (m N:ℝ)^2 ≤ f N a := by
    filter_upwards [w] with N h
    exact ⟨div_nonneg h.2.1 (sq_nonneg _),(div_le_self h.2.1
      (one_le_pow₀ (by exact_mod_cast NeZero.one_le))).trans (h.2.2.trans h.1)⟩
  refine controlled_laws L q k s v (j.mul_left 12) ?_
  filter_upwards [v] with N d
  have p : 0 < (m N:ℝ) := by exact_mod_cast NeZero.pos _
  refine (mul_le_mul_of_nonneg_left ((L N).average_cap (sub_nonneg.mpr d.2))
    (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

variable (G : ∀ N, Config (m N) → ℝ)

theorem inserted (p : ∀ N, Continuous (G N)) (z : ∀ N U, 0 ≤ G N U)
    (e : ∀ N, 0 < ∫ U, G N U ∂linkMeasure (m N))
    (q : a ≤ b) (k : 0 < c) (s : ∀ N, rises a b c (f N))
    (w : ∀ᶠ N in atTop, 1 ≤ f N a ∧ 0 ≤ u N ∧ u N ≤ 1)
    (j : Summable fun N => (u N)^2) (P : Bool) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ᶠ N in atTop,
        (anchored P (f N a) (G N) (p N) (z N) (e N)).Stable
          (f N x) (u N / (m N:ℝ)^2) ε :=
  coarse_stable _ q k s w j

end TiltLaw

end ExactContacts.Curvature
