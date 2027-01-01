import ExactContacts.ReferenceColumn

/-!
# A universal volume price for each fixed nonzero separated pair
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}
open LatticeGap.Xi
open scoped ComplexOrder
variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test} {i N : ℕ}
    (t : ExactContacts.Marked.Profiles X.d f g) (e : 2*X.d ≤ P.tr.side i)

theorem volume_tends (X : Xi.Auxiliary P) :
    Tendsto (fun N => (X.size N)^4) atTop atTop :=
  (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp (size_tends X)

theorem mask_late (X : Xi.Auxiliary P) (f g : GoT.Test) :
    ∀ᶠ N in atTop, ∀ x y, profileMask X N f g x y ≤ 2^((X.size N)^4) := by
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp (volume_tends X)).eventually
    (eventually_ge_atTop (1 + ‖folded X.d f‖ * ‖folded X.d g‖))] with N h
  exact fun x y => (mask_price X N f g x y).trans h

theorem pair_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    Real.exp (P.tr.β i N)^(6*(X.size N)^4)*c^((X.size N)^4)*
        (Real.sqrt (P.tr.β i N+1))⁻¹^(9*(X.size N)^4+3) ≤
      ExactContacts.Marked.total X i N f g := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨c,h,B,z⟩ := column_floor (referenceCost_pos p) (chart_positive p.s).le
  obtain ⟨D,y⟩ := large_chart (chartPrice p.s)
  refine ⟨c,h,?_⟩
  intro P X f g t u v
  obtain ⟨R,w⟩ := folded_lower X.d_pos t u v
  obtain ⟨M,m,a⟩ := even_accuracy p.s (folded X.d f) (folded X.d g) (half_pos w.1)
  have j := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).comp (volume_tends X)
  filter_upwards [(size_tends X).eventually a,(size_tends X).eventually (eventually_ge_atTop (max B D)),
    j.eventually_le_const (half_pos w.1),mask_late X f g] with N d b q r
  intro i e k
  rw [←profile_zero t N e]
  exact z (X.lattice N) (by change B ≤ X.size N; omega) _ _ _ (reference_chart p.s _)
    (P.tr.β_nonneg i N) k (mask_nonneg t N) r (column_invariant t e N)
    (reference_value t e p m w (d (X.lattice N).even) q (y _ (by omega)))

theorem pair_ratio :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    max (∫ A, gaugeDensity (P.tr.β i N) A ∂linkMeasure (X.size N))
        (∫ A, Magnetic.gaugeDensity (P.tr.β i N) A ∂linkMeasure (X.size N)) ≤
      C^((X.size N)^4)*ExactContacts.Marked.total X i N f g := by
  obtain ⟨c,h,q⟩ := pair_floor
  have k := gaugeCost_pos (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨max 1 (gaugeCost 2/c),le_max_left _ _,?_⟩
  intro P X f g t u v
  filter_upwards [q t u v] with N b
  intro i d y
  have j := gauge_ceiling (P.tr.β_nonneg i N) (by norm_num) (fitted_scale _ y)
  have s := b i d y
  rw [mul_right_comm] at j s
  exact (compare_price h k.le j s).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (total_nonnegative i N t))

end ExactContacts.Radial
