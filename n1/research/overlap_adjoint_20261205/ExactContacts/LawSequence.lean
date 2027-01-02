import ExactContacts.ChangeAlmost

/-!
# Change of mean on one full cutoff sequence for almost every schedule parameter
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
  {r : ℕ → ℝ} (L : ∀ j, TiltLaw (m j) P)

theorem change_ae (u : a ≤ b) (k : 0 < c)
    (s : ∀ N, rises a b c (f N))
    (w : ∀ᶠ N in atTop, 0 ≤ r N ∧ r N ≤ f N a)
    {g : ℕ → ℝ} (j : Summable g)
    (e : ∀ᶠ N in atTop, (r N)^2 * (L N).average (f N a - r N) ≤ g N) :
    ∀ᵐ x ∂volume.restrict (Set.Icc a b),
      Tendsto (fun N => (L N).change (f N x) (r N)) atTop (𝓝 0) := by
  refine vanishing (j.mul_left (2/c)) ?_
  filter_upwards [w,e] with N v t
  refine ⟨?_,(L N).change_int u v.1 k (s N) v.2,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x y
    exact (L N).change_nn (change_on k (s N) v.2 y) v.1
  refine ((L N).averaged_change u v.1 k (s N) v.2).trans ?_
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left t
    (by positivity : 0 ≤ 2/c))

theorem inverse_summable : Summable (fun N : ℕ => (1/(N+1:ℝ))^2) := by
  have j := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  simpa only [Nat.cast_add,Nat.cast_one,div_pow,one_pow] using j

end TiltLaw

end ExactContacts.Curvature
