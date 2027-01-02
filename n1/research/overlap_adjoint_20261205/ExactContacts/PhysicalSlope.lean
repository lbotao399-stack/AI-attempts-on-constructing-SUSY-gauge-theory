import ExactContacts.LinearCost
import ExactContacts.RelativePair

/-!
# One relative Lipschitz base for all fixed nonzero folded measurements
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
variable {m : ℝ}

theorem vacuum_slope :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ N : ℕ, ∀ b : Geometry, N ≤ b.n →
    ∀ β : ℝ, 0 ≤ β → β ≤ (b.n:ℝ)^2 → ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
    |(Magnetic.vacuum b.n β m).re - (Magnetic.vacuum b.n β 0).re| ≤
      D^(b.n^4)*m*(Magnetic.vacuum b.n β 0).re := by
  obtain ⟨K,k,N,z⟩ := p_ratio
  refine ⟨insertionCost*K,one_le_mul_of_one_le_of_one_le insertionCost_ge k,N,?_⟩
  intro b v β q r m p u
  exact (law_vacuum b β p u).trans (relative_slope (integral_nonneg
    (Recon.Flux.density_nonneg _)) p ((le_max_right _ _).trans (z b v β q r)) (price_vac _ p))

theorem numerator_slope :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
    |massiveIntegral (P.tr.β i N) m (profileMask X N f g) - ExactContacts.Marked.total X i N f g| ≤
      D^((X.size N)^4)*m*ExactContacts.Marked.total X i N f g := by
  obtain ⟨K,k,z⟩ := pair_ratio
  refine ⟨insertionCost*K,one_le_mul_of_one_le_of_one_le insertionCost_ge k,?_⟩
  intro P X f g t u v
  filter_upwards [z t u v,mask_late X f g] with N w h
  intro i e l m p q
  have r := law_column (X.lattice N) (P.tr.β i N) p q (w:=profileMask X N f g)
    (fun x y => by rw [abs_of_nonneg (mask_nonneg t N x y)]; exact h x y)
  rw [profile_zero t N e] at r
  exact r.trans (relative_slope (integral_nonneg (Recon.Flux.density_nonneg _)) p
    ((le_max_right _ _).trans (w _ e l)) (price_scale _ p))

theorem pair_slope :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g → f ≠ 0 → g ≠ 0 →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
    ‖massivePair X i N f g m - X.pair i N f g‖ ≤
      2*(D^((X.size N)^4)*m)*(X.pair i N f g).re := by
  obtain ⟨A,h,L,y⟩ := vacuum_slope
  obtain ⟨B,k,z⟩ := numerator_slope
  refine ⟨max A B,h.trans (le_max_left _ _),?_⟩
  intro P X f g t u v
  filter_upwards [(size_tends X).eventually (eventually_ge_atTop L),z t u v] with N l a
  intro i e r m p q
  have x := total_nonnegative i N t
  have b := MagneticVacuum.original_pos X i N
  rw [massive_ratio t e N p q,pair_value N (aligned_pair X e) t,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]
  have j := zero_lt_one.trans_le h
  refine ratio_shift x b (vacuum_order (X.lattice N) _ le_rfl p q)
    (scale_pos X i N).le (by positivity) ?_ ?_
  · exact (a _ e r m p q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans k)
        (le_max_right _ _) _) p) x)
  exact (y (X.lattice N) l _ (P.tr.β_nonneg i N) r m p q).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ j.le (le_max_left _ _) _) p) b.le)

end ExactContacts.Radial
