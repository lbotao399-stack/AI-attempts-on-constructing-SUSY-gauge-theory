import ExactContacts.FluxAbsolute
import ExactContacts.FluxVacua

/-! # Absolute error when the same moving window is removed in both integrals -/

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

def bad (i N : ℕ) := rough true (s i N) (t i N)

def lost (i N : ℕ) :=
  (∫ A in bad X s t i N, Curvature.weight true (Q.tr.β i N) A ∂linkMeasure (X.size N)) /
    mass true (X.size N) (Q.tr.β i N)

/-- Full complex numerator over the complement, divided by the actual
massless vacuum integrated over that complement. -/
def restrictedPair (i N : ℕ) (f g : GoT.Test) :=
  (((X.Z i N * Q.tr.a N)^2:ℝ):ℂ) *
    (∫ A in (bad X s t i N)ᶜ, Marked.density X i N f g A ∂linkMeasure (X.size N)) /
      (remaining X (bad X s t) i N:ℂ)

theorem left_mass (i N : ℕ) :
    1 - lost X s t i N =
      remaining X (bad X s t) i N / (Magnetic.vacuum (X.size N) (Q.tr.β i N) 0).re := by
  have v := MagneticVacuum.original_pos X i N
  have z := integral_add_compl (rough_closed true (s i N) (t i N)).measurableSet
    (Curvature.weight_int (X.lattice N) true (Q.tr.β i N))
  rw [weight_mass (X.lattice N)] at z
  simp only [lost,remaining,bad,vacuum_weight (X.lattice N)]
  rw [one_sub_div (Curvature.positive (X.lattice N) true (Q.tr.β_nonneg i N)).ne',
    sub_eq_of_eq_add' z.symm]
  rfl

theorem left_quotient (i N : ℕ) (f g : GoT.Test)
    (d : 2*X.d ≤ Q.tr.side i) (u : SepP X.d [f,g]) :
    restrictedPair X s t i N f g =
      (X.pair i N f g - part X i N f g (bad X s t i N)) / ((1-lost X s t i N:ℝ):ℂ) := by
  rw [←part_original X i N f g d u,←part_split _ _ _ _ _
    (show MeasurableSet (bad X s t i N) from (rough_closed true _ _).measurableSet),
    add_sub_cancel_left,left_mass,Complex.ofReal_div,restrictedPair,part]
  exact (div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr
    (MagneticVacuum.original_pos X i N).ne') _ _).symm

theorem lost_zero {i : ℕ} (p : ∀ᶠ N in atTop, 0 < t i N)
    (e : Tendsto (fun N => ((s i N).card:ℝ) / (Q.tr.β i N * t i N ^ 2)) atTop (𝓝 0)) :
    Tendsto (lost X s t i) atTop (𝓝 0) :=
  cutoff X i (fun _ => true) (s i) (t i) p e

theorem bad_variation {f g : GoT.Test} (u : SepP X.d [f,g]) (h : SpreadBound X)
    (p : ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < t i N)
    (e : ∀ᶠ i in atTop, Tendsto (fun N => ((s i N).card:ℝ) / (Q.tr.β i N * t i N ^ 2)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop,
      Tendsto (fun N => variation X i N f g (bad X s t i N)) atTop (𝓝 0) := by
  obtain ⟨C,_,q⟩ := window_variation X u h
  filter_upwards [p,e,q] with i a v b
  have z := v.const_mul C
  rw [mul_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (.of_forall fun _ => variation_nonneg _ _ _ _ _ _) ?_
  filter_upwards [a,b] with N l m
  exact m (s i N) _ l

end ExactContacts.FluxShift
