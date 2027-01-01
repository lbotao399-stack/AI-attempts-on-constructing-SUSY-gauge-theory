import ExactContacts.MassScale

/-!
# The relative marked error is uniform on the entire small mass interval
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test} {i : ℕ}
  (t : Profiles X.d f g) (b : 2*X.d ≤ P.tr.side i)
include t

theorem profile_zero (N : ℕ) (s : 2*X.d ≤ P.tr.side i) :
    massiveIntegral (P.tr.β i N) 0 (profileMask X N f g) = total X i N f g := by
  simp only [massiveIntegral,total,profile_marked t s,column_zero (X.lattice N)]

theorem numerator_relative (u : f ≠ 0) (v : g ≠ 0) {q : ℝ} (h : 0 < q) :
    ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ m : ℝ, 0 ≤ m → m ≤ smallMass (X.size N) →
      |massiveIntegral (P.tr.β i N) m (profileMask X N f g) - total X i N f g| ≤
        q^((X.size N)^4) * total X i N f g := by
  obtain ⟨d,y,a⟩ := pair_base t u v
  have k := le_add_of_nonneg_right (a:=(1:ℝ))
    (mul_nonneg (norm_nonneg (folded X.d f)) (norm_nonneg (folded X.d g)))
  filter_upwards [a,(size_tends X).eventually (interval_error
    (one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 36) k) y h)] with N z r
  intro i s e m x l
  rw [←profile_zero t N s]
  have w := weighted_error_mass (X.lattice N) (P.tr.β_nonneg i N) x
    (l.trans (mass_interval _).2) k (w:=profileMask X N f g) (fun i j => by
      rw [abs_of_nonneg (mask_nonneg t N _ _)]
      exact mask_price X N f g i j)
  rw [profile_zero t N s] at w ⊢
  exact w.trans ((r m l _).trans (mul_le_mul_of_nonneg_left (z i s e) (by positivity)))

include b in
theorem massive_ratio (N : ℕ) {m : ℝ} (u : 0 ≤ m) (v : m ≤ 1) :
    massivePair X i N f g m =
      (((X.Z i N * P.tr.a N)^2 * massiveIntegral (P.tr.β i N) m (profileMask X N f g) /
        (Magnetic.vacuum (X.size N) (P.tr.β i N) m).re : ℝ) : ℂ) := by
  unfold massivePair
  conv_lhs =>
    lhs
    unfold Magnetic.integral
  simp only [massive_read t b N u v,Complex.ofReal_div,
    probe_integral (X.lattice N) _ u v,Complex.ofReal_re]
  congr 1
  rw [massiveIntegral,←integral_const_mul]
  exact integral_ofReal

end ExactContacts.Marked
