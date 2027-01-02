import ExactContacts.Domination
import MagneticVacuum.Menu

/-!
# Removing the vacuum divisor and both factors of the physical spacing

All statements here concern the specified pair on P. The single
identity about the A contact is proved separately in Pair.lean.
-/

noncomputable section
open scoped ComplexOrder
open MeasureTheory LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open MagneticVacuum LatticeDag.Xi
namespace ExactContacts.Marked

variable {P : Programme} {X : Auxiliary P} {i : ℕ} (N : ℕ) {f g F G : GoT.Test}

def Matched (X : Auxiliary P) (i : ℕ) : Prop :=
  ∀ N f, tsupport (f : GoT.Test) ⊆ cube X.d →
    X.plus i N f = smear X i N f

variable (h : Matched X i)

include h in
theorem numerator_aligned (s : SepP X.d [f,g]) :
    numerator X i N (f,g) = Magnetic.integral (P.tr.β i N) 0
      (fun U => smear X i N f U * smear X i N g U) := by
  simp only [MagneticVacuum.numerator,h N f (s.1 f (by simp)).2,h N g (s.1 g (by simp)).2]

include h in
theorem numerator_value (t : Profiles X.d f g) :
    numerator X i N (f,g) = (((X.Z i N * P.tr.a N)^2 * total X i N f g : ℝ) : ℂ) := by
  rw [numerator_aligned N h t.sep,integral_smear i N t]

theorem divisor (X : Auxiliary P) (i N : ℕ) :
    Magnetic.vacuum (X.size N) (P.tr.β i N) 0 =
      ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) :=
  Complex.ext rfl (vacuum_real _)

include h in
theorem pair_value (t : Profiles X.d f g) :
    X.pair i N f g = ((((X.Z i N * P.tr.a N)^2 * total X i N f g) /
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℝ) : ℂ) := by
  change numerator X i N (f,g) / _ = _
  rw [numerator_value N h t,Complex.ofReal_div,← divisor X i N]

include h in
theorem pair_nonnegative (t : Profiles X.d f g) : 0 ≤ X.pair i N f g := by
  rw [pair_value N h t]
  exact Complex.nonneg_iff.mpr ⟨div_nonneg
    (mul_nonneg (sq_nonneg _) (total_nonnegative i N t)) (original_pos X i N).le,rfl⟩

theorem scale_pos (X : Auxiliary P) (i N : ℕ) : 0 < (X.Z i N * P.tr.a N)^2 :=
  pow_pos (mul_pos (X.Z_pos i N) (P.tr.a_pos N)) _

include h in
theorem pair_pos_iff (t : Profiles X.d f g) :
    0 < (X.pair i N f g).re ↔ (event X i N f g).Nonempty := by
  rw [pair_value N h t,Complex.ofReal_re,lt_div_iff₀ (original_pos X i N),zero_mul,
    mul_pos_iff_of_pos_left (scale_pos X i N),total_pos_iff i N t]

include h in
theorem pair_lower_iff (t : Profiles X.d f g) (b : ℝ) :
    b ≤ ‖X.pair i N f g‖ ↔
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
        (X.Z i N * P.tr.a N)^2 * total X i N f g := by
  rw [norm_re (pair_nonnegative N h t),pair_value N h t,Complex.ofReal_re,
    le_div_iff₀ (original_pos X i N)]

include h in
theorem pair_domination (s : SepP X.d [f,g]) (t : Profiles X.d F G)
    (p : ∀ x, ‖f x‖ ≤ (F x).re) (q : ∀ y, ‖g y‖ ≤ (G y).re) :
    ‖X.pair i N f g‖ ≤ ‖X.pair i N F G‖ := by
  apply (pair_lower_iff N h t _).mpr
  refine le_trans ((numerator_norm X i N (f,g) _).mpr le_rfl) ?_
  rw [numerator_aligned N h s]
  exact dominated_integral i N t p q

end ExactContacts.Marked
