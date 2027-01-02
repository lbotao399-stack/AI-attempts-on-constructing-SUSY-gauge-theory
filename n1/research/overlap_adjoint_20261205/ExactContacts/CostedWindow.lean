import ExactContacts.ShiftedChoice

/-!
# Square-root growth on the sole hypothesis of a lower-endpoint moment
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

theorem controlled_laws (q : a ≤ b) (k : 0 < c) (s : ∀ N, rises a b c (f N))
    (w : ∀ᶠ N in atTop, 0 ≤ r N ∧ r N ≤ f N a)
    {v : ℕ → ℝ} (j : Summable v)
    (d : ∀ᶠ N in atTop, (r N)^2 * (L N).average (f N a - r N) ≤ v N) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ᶠ N in atTop, (L N).Stable (f N x) (r N) ε := by
  filter_upwards [change_ae L q k s w j d, ae_restrict_mem measurableSet_Icc] with x g t
  intro ε p y
  filter_upwards [w,(g.const_mul 32).eventually_le_const
    (show 32*0 < ε^2 by rw [mul_zero];positivity)] with N h e
  exact (L N).stable (change_on k (s N) h.2 t) h.1 p y e

theorem warm_price (a : 2 ≤ β) (v : 0 ≤ x) (d : x ≤ 1/4) (p : 0 < C)
    (j : l.warmCost β C) :
    (radius n β x)^2 * l.average (β-radius n β x) ≤ 4*Real.log C*x^2 := by
  have q : 0 < β := by linarith only [a]
  have z := radius_small n a (by linarith only [d] : 2*x ≤ 1/2)
  rw [show radius n β (2*x) = 2*radius n β x by unfold radius;ring] at z
  have h := l.warm_mean q.le (radius_nonneg n β v) (by linarith only [z]) p j
  apply le_of_mul_le_mul_right _ q
  have g := mul_le_mul_of_nonneg_left h (sq_nonneg (radius n β x))
  rw [mul_left_comm _ (4*Real.log C),radius_power q.le] at g
  linarith only [g]

theorem warm_stable (q : a ≤ b) (k : 0 < c) (s : ∀ N, rises a b c (f N))
    (w : ∀ᶠ N in atTop, 2 ≤ f N a ∧ 0 ≤ u N ∧ u N ≤ 1/4)
    (j : Summable fun N => (u N)^2) (p : 0 < C)
    (e : ∀ᶠ N in atTop, (L N).warmCost (f N a) C) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ᶠ N in atTop,
        (L N).Stable (f N x) (radius (m N) (f N a) (u N)) ε := by
  refine controlled_laws L q k s ?_ (j.mul_left (4*Real.log C)) ?_
  · filter_upwards [w] with N d
    exact ⟨radius_nonneg _ _ d.2.1,(radius_small _ d.1
      (d.2.2.trans (by norm_num))).trans (by linarith only [d.1])⟩
  filter_upwards [w,e] with N d t
  exact (L N).warm_price d.1 d.2.1 d.2.2 p t

end TiltLaw

end ExactContacts.Curvature
