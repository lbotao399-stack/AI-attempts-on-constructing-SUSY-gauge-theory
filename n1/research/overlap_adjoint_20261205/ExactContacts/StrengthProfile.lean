import ExactContacts.SourceScale
import ExactContacts.ChiralProfile

/-!
# Uniform relative error on every nonzero positive separated pair
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test}

def sourceRead (X : Xi.Auxiliary P) (i N : ℕ) (f g : GoT.Test) :=
  (X.Z i N * P.tr.a N)^2 *
    (chiralPair X i N f g (strength (X.size N)) / strength (X.size N)^4) /
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem mask_price (X : Xi.Auxiliary P) (N : ℕ) (f g : GoT.Test) (p q : Point (X.size N)) :
    profileMask X N f g p q ≤ 1 + ‖folded X.d f‖ * ‖folded X.d g‖ := by
  rw [profileMask]
  refine (le_abs_self _).trans ((abs_mul _ _).le.trans ?_)
  exact le_add_of_nonneg_of_le zero_le_one
    (mul_le_mul ((folded X.d f).norm_coe_le_norm _) ((folded X.d g).norm_coe_le_norm _)
      (abs_nonneg _) (norm_nonneg _))

theorem source_accuracy (t : Profiles X.d f g) (a : f ≠ 0) (b : g ≠ 0) {q : ℝ} (e : 0 < q) :
    ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
      (X.pair i N f g).re ≤ sourceRead X i N f g ∧
      sourceRead X i N f g ≤ (1+q^((X.size N)^4)) * (X.pair i N f g).re := by
  obtain ⟨d,u,y⟩ := pair_base t a b
  have k := le_add_of_nonneg_right (a:=(1:ℝ))
    (mul_nonneg (norm_nonneg (folded X.d f)) (norm_nonneg (folded X.d g)))
  filter_upwards [y,(size_tends X).eventually (probe_loss k u e)] with N z r
  intro i h v
  have w := ((profile_bracket t h N).relative (X.size N) ((r _ (P.tr.β_nonneg i N) _
    (mask_price X N f g)).trans (mul_le_mul_of_nonneg_left (z i h v) (by positivity))))
  rw [sourceRead,pair_value N (aligned_pair X h) t,Complex.ofReal_re,←mul_div_assoc (1+_),
    mul_left_comm (1+_),add_mul 1,one_mul]
  have s := (scale_pos X i N).le
  have j := (MagneticVacuum.original_pos X i N).le
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w.1 s) j,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w.2 s) j⟩

end ExactContacts.Marked
