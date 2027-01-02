import ExactContacts.FluxLocalSource

/-! # Physical total variation on complex separated profiles -/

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

attribute [local instance] Radial.linkProb
variable {Q : Programme} (X : Auxiliary Q) (i N : ℕ) (f g : GoT.Test)

/-- Restricted numerator with the original uncut vacuum in the divisor. -/
def part (S : Set (Config (X.size N))) : ℂ :=
  (((X.Z i N * Q.tr.a N)^2:ℝ):ℂ) *
    (∫ A in S, Marked.density X i N f g A ∂linkMeasure (X.size N)) /
      ((Magnetic.vacuum (X.size N) (Q.tr.β i N) 0).re:ℂ)

theorem part_le (S : Set (Config (X.size N))) :
    ‖part X i N f g S‖ ≤ variation X i N f g S := by
  rw [part,variation,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (scale_pos X i N).le,Real.norm_of_nonneg (MagneticVacuum.original_pos X i N).le]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (scale_pos _ _ _).le)
    (MagneticVacuum.original_pos _ _ _).le

theorem part_original (d : 2*X.d ≤ Q.tr.side i) (s : SepP X.d [f,g]) :
    part X i N f g Set.univ = X.pair i N f g := by
  change _ = MagneticVacuum.numerator X i N (f,g) / _
  rw [part,Measure.restrict_univ,numerator_aligned N (aligned_pair X d) s,divisor X i N]
  unfold Magnetic.integral
  simp only [density_eq,integral_const_mul,Complex.ofReal_re]

theorem part_split {S : Set (Config (X.size N))} (m : MeasurableSet S) :
    part X i N f g S + part X i N f g Sᶜ = part X i N f g Set.univ := by
  have H := (Marked.density_continuous X i N f g).integrable_of_hasCompactSupport
    (μ:=linkMeasure (X.size N)) (HasCompactSupport.of_compactSpace _)
  rw [part,part,part,←add_div,←mul_add,integral_add_compl m H,Measure.restrict_univ]

theorem variation_bound (s : SepP X.d [f,g]) (h : SpreadBound X) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, variation X i N f g Set.univ ≤ C := by
  obtain ⟨d,B,a,b,j⟩ := dominated X s
  obtain ⟨C,l⟩ := h d a
  refine ⟨B*C,?_⟩
  filter_upwards [l] with i z
  filter_upwards [z] with N m
  have H := (Marked.density_continuous X i N f g).integrable_of_hasCompactSupport
    (μ:=linkMeasure (X.size N)) (HasCompactSupport.of_compactSpace _)
  have M := integral_mono H.norm ((spread_integrable (X.lattice N) (Q.tr.β i N) d).const_mul B)
    (j i N d le_rfl)
  rw [integral_const_mul,←spread] at M
  rw [variation,Measure.restrict_univ,div_le_iff₀ (MagneticVacuum.original_pos X i N)]
  have u := mul_le_mul_of_nonneg_left M (scale_pos X i N).le
  linarith only [u,mul_le_mul_of_nonneg_left m b.le]

theorem total_variation_iff :
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, variation X i N f g Set.univ ≤ C) := by
  constructor
  · exact fun h f g s => variation_bound X f g s ((pairs_iff_spread X).mp h)
  intro h f g s
  obtain ⟨C,v⟩ := h f g s
  refine ⟨C,?_⟩
  filter_upwards [v,Q.tr.side_lim.eventually_ge_atTop (2*X.d)] with i a d
  filter_upwards [a] with N k
  rw [←part_original X i N f g d s]
  exact (part_le _ _ _ _ _ _).trans k

end ExactContacts.FluxShift
