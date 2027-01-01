import ExactContacts.TreeBase

/-!
# Uniform volume powers for any nonnegative nonzero separated pair
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}

theorem pair_base (t : Profiles X.d f g) (a : f ≠ 0) (b : g ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i →
      P.tr.β i N ≤ (X.size N:ℝ)^2 →
      Real.exp (P.tr.β i N)^(6*(X.size N)^4) * (d*(X.size N:ℝ)⁻¹^9)^((X.size N)^4) ≤
        total X i N f g := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨R,w⟩ := folded_lower X.d_pos t a b
  obtain ⟨M,m,v⟩ := even_accuracy p.s (folded X.d f) (folded X.d g) (half_pos w.1)
  obtain ⟨d,u,y⟩ := marked_base p m w.1
  refine ⟨d,u,?_⟩
  filter_upwards [(size_tends X).eventually v] with N z
  intro i s h
  apply le_trans (y (X.size N) _ (P.tr.β_nonneg i N) h)
  apply le_of_mul_le_mul_left _ (scale_pos X i N)
  refine le_trans ?_ (tree_numerator p i N t w m (z (X.lattice N).even) s)
  unfold treeMass twoFloor
  exact le_of_eq (by ring)

theorem fixed_spread (t : Profiles X.d f g) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, 2*X.d ≤ P.tr.side i → ∀ N : ℕ,
      total X i N f g ≤ C * spread (X.size N) (P.tr.β i N) r := by
  have j := separated_of_tests t.sep
  obtain ⟨r,p,q⟩ := positive_radius X.d_pos (j.first.prod j.second) j.inside
  let A := SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g
  have u : 0 ≤ A := mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  refine ⟨r/4,by positivity,512*A+1,by positivity,fun i a N => ?_⟩
  have z := MagneticVacuum.original_pos X i N
  have w := measure_norm N (aligned_pair X a) t.sep
  rw [pair_value N (aligned_pair X a) t,Complex.norm_real,Real.norm_eq_abs] at w
  have h := (le_abs_self _).trans (w.trans
    (mul_le_mul_of_nonneg_left (local_upper X i N q) u))
  rw [away_formula,←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right z] at h
  have k := mul_le_mul_of_nonneg_left (tail_le (X.lattice N) (P.tr.β i N) p) u
  have e : 0 ≤ spread (X.size N) (P.tr.β i N) (r/4) :=
    integral_nonneg (spread_nonneg (X.lattice N) _ _)
  apply le_of_mul_le_mul_left _ (scale_pos X i N)
  unfold A at k ⊢
  linarith! only [h,mul_le_mul_of_nonneg_left k (scale_pos X i N).le,
    mul_nonneg (scale_pos X i N).le e]

end ExactContacts.Marked
