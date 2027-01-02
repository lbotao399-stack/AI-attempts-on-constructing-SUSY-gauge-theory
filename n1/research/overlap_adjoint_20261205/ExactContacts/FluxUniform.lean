import ExactContacts.FluxMoment
import ExactContacts.FluxVacua

/-! # Uniform cost on the original magnetic vacuum and all weighted projections -/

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

theorem projection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : Programme} (X : Auxiliary Q), ∃ r : ℝ, 0 < r ∧
      ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ Q.tr.side i → 0 < Q.tr.β i N →
      Q.tr.β i N ≤ (X.size N:ℝ)^2 → ∀ R, R ≤ r →
      ∀ (s : Finset (Site (X.size N))) (t : ℝ), 0 < t →
      (∫ A in rough true s t, Marked.spreadDensity (Q.tr.β i N) R A ∂linkMeasure (X.size N)) ≤
        C * (s.card / (Q.tr.β i N * t^2)) * spread (X.size N) (Q.tr.β i N) R := by
  obtain ⟨c,p,f⟩ := spread_floor
  refine ⟨8 * max 1 (2*upperCost/c),mul_pos (by norm_num)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),?_⟩
  intro Q X
  obtain ⟨r,h,q⟩ := f X
  refine ⟨r,h,?_⟩
  filter_upwards [q] with N u
  intro i d v k R l s t e
  exact spread_rough (X.lattice N) R p k (u i d k R l) s e v

theorem vacuum_weight (b : Geometry) (β : ℝ) (A : Config b.n) :
    twistedGauge β A * emptyRead A = Curvature.weight true β A := by
  apply Complex.ofReal_injective
  rw [← vacuum_density b.even,←vacuum_density_P b]

theorem retained_vacuum (b : Geometry) (β : ℝ) (s : Set (Config b.n))
    (h : MeasurableSet s)
    (p : (∫ A in s, Curvature.weight true β A ∂linkMeasure b.n) ≤ mass true b.n β / 2) :
    let M := ∫ A in sᶜ, twistedGauge β A * emptyRead A ∂linkMeasure b.n
    M ≤ mass true b.n β ∧ mass true b.n β ≤ 2 * M := by
  have u := Curvature.weight_int b true β
  dsimp only
  simp only [vacuum_weight b]
  constructor
  · rw [← weight_mass b]
    exact setIntegral_le_integral u (.of_forall (Curvature.weight_nonneg _ _))
  have e := integral_add_compl h u
  rw [weight_mass b] at e
  linarith only [p,e]

end ExactContacts.FluxShift
