import ExactContacts.FluxCompare

/-! # Small moving windows can be excluded from every magnetic test -/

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

theorem preserved_windows :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Q : Programme} (X : Auxiliary Q)
      (s : ∀ _i N : ℕ, Finset (Site (X.size N))) (t : ℕ → ℕ → ℝ),
      (∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < t i N ∧
        ((s i N).card:ℝ) / (Q.tr.β i N * (t i N)^2) ≤ δ) →
      Preserved X (fun i N => rough true (s i N) (t i N)) := by
  obtain ⟨C,p,K,h⟩ := rough_bound
  obtain ⟨D,v,k⟩ := projection_bound
  refine ⟨min ((1/2)/C) ((1/2)/D),by positivity,?_⟩
  intro Q X s t a
  obtain ⟨r,w,u⟩ := k X
  refine preserved_of_comparison X _ w ?_
  filter_upwards [a,Q.tr.side_lim.eventually_ge_atTop (2*X.d)] with i e m
  filter_upwards [e,u,(size_tends X).eventually_ge_atTop K,running_ceiling X i,
    (running Q.tr i).eventually_ge_atTop 1] with N f b j l g
  have y := zero_lt_one.trans_le g
  apply comparison_at X _ (rough_closed true (s i N) (t i N)).measurableSet
  · have q := (h (X.lattice N) j _ g l true (s i N) _ f.1).trans
      ((le_div_iff₀' p).mp (le_min_iff.mp f.2).1)
    have z := (div_le_iff₀ (Curvature.positive (X.lattice N) true y.le)).mp q
    exact z.trans_eq (by ring)
  intro R z
  refine (b i m y l R z (s i N) _ f.1).trans ?_
  have q := (le_div_iff₀' v).mp (le_min_iff.mp f.2).2
  exact (mul_le_mul_of_nonneg_right q
    (integral_nonneg (spread_nonneg (X.lattice N) _ _))).trans_eq (by rw [one_div,div_eq_inv_mul]; rfl)

end ExactContacts.FluxShift
