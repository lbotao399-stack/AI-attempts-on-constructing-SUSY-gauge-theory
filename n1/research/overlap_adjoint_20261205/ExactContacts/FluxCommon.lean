import ExactContacts.FluxDelete

/-! # Common cutoff limits of the original and restricted complex magnetic pairs -/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open LatticeGap LatticeGap.Xi LatticeMove LatticeDag.Exchange
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.NativePTransitions947 XuGap.NativePTransitionCocycle947
open XuGap.NativePSU2947 XuGap.MagneticGrid
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open ExactContacts.Marked ExactContacts.Curvature
namespace ExactContacts.FluxShift

variable {n : ℕ} [NeZero n]

variable {Q : Programme} (X : Auxiliary Q)
  (s : ∀ _i N, Finset (Site (X.size N))) (t : ℕ → ℕ → ℝ)

theorem same_limits {f g : GoT.Test} (u : SepP X.d [f,g])
    (h : ∀ f g : GoT.Test, SepP X.d [f,g] → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ‖X.pair i N f g‖ ≤ C)
    (p : ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < t i N)
    (e : ∀ᶠ i in atTop, Tendsto (fun N => ((s i N).card:ℝ) / (Q.tr.β i N * t i N ^ 2)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ z : ℂ,
      Tendsto (fun j => restrictedPair X s t i (n j) f g) atTop (𝓝 z) ↔
        Tendsto (fun j => X.pair i (n j) f g) atTop (𝓝 z) := by
  filter_upwards [p,e,bad_variation X s t u ((pairs_iff_spread X).mp h) p e,
    Q.tr.side_lim.eventually_ge_atTop (2*X.d)] with i a b c d
  have w : Tendsto (fun N => part X i N f g (bad X s t i N)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c
        (fun _ => norm_nonneg _) (fun _ => part_le _ _ _ _ _ _))
  have r : Tendsto (fun N => ((1-lost X s t i N:ℝ):ℂ)) atTop (𝓝 1) := by
    simpa only [sub_zero,Complex.ofReal_one,Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((lost_zero X s t a b).const_sub (1:ℝ)))
  intro n k z
  simp only [left_quotient X s t i _ f g d u]
  constructor
  · intro l
    have q := (l.mul (r.comp k)).add (w.comp k)
    rw [mul_one,add_zero] at q
    apply q.congr'
    filter_upwards [(r.comp k).eventually_ne one_ne_zero] with j v
    simp only [Function.comp_apply] at v ⊢
    rw [div_mul_cancel₀ _ v,sub_add_cancel]
  intro l
  have q := (l.sub (w.comp k)).div (r.comp k) one_ne_zero
  rw [sub_zero,div_one] at q
  exact q

end ExactContacts.FluxShift
