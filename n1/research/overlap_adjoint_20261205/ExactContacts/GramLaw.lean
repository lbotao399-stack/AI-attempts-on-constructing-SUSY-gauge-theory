import ExactContacts.MassLaw

/-!
# The pair as a Gram minor under the massive positive law
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def minorAt (m : ℝ) (p q : Point n) (U : Config n) :=
  if p = q then 0 else
    (minor (gram (Magnetic.overlap U) (deformed (Magnetic.overlap U) m)⁻¹ m) p q).re

def minorColumn (m : ℝ) (w : Point n → Point n → ℝ) (U : Config n) :=
  ∑ p, ∑ q, w p q * minorAt m p q U

variable (b : Geometry) (β : ℝ) {m : ℝ} (u : 0 < m) (v : m ≤ 1)
include u v

theorem original_entry (p q : Point b.n) (U : Config b.n) :
    probe β m U * minorAt m p q U = massiveEntry β m p q U := by
  rw [minorAt,massiveEntry,probe]
  split
  · exact mul_zero _
  next d =>
    by_cases h : twistedGauge β U = 0
    · rw [h,zero_mul,zero_mul,zero_mul]
    have a : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
    obtain ⟨F,t⟩ := massive_resolvent a u v
    have k := congrArg Complex.re (switched_positive_mass b a d u v)
    rw [formula t d,mass_value b a u v,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.ofReal_re] at k
    rw [Matrix.inv_eq_right_inv t.inverse,←k,mul_assoc,mul_comm (magnitude _)]

theorem original_column (w : Point b.n → Point b.n → ℝ) (U : Config b.n) :
    probe β m U * minorColumn m w U = massiveColumn β m w U := by
  unfold minorColumn massiveColumn
  simp only [Finset.mul_sum,mul_left_comm (probe β m U),original_entry b β u v]

variable {P : Programme} {X : Xi.Auxiliary P} {i : ℕ} {f g : GoT.Test}

theorem gram_expectation (t : Profiles X.d f g) (a : 2*X.d ≤ P.tr.side i) (N : ℕ) :
    Integrable (minorColumn m (profileMask X N f g)) (probeLaw (X.size N) (P.tr.β i N) m) ∧
    massivePair X i N f g m =
      (((X.Z i N * P.tr.a N)^2 * ∫ U, minorColumn m (profileMask X N f g) U
        ∂probeLaw (X.size N) (P.tr.β i N) m : ℝ) : ℂ) := by
  have w := massive_positive u.le v X i N
  constructor
  · apply probability_finite (X.lattice N) _ u.le v w
    simp only [original_column (X.lattice N) _ u v]
    exact massive_integrable (X.lattice N) _ _ _
  rw [massive_ratio t a N u.le v,probability_reading (X.lattice N) _ u.le v w]
  simp only [original_column (X.lattice N) _ u v,massiveIntegral,mul_div_assoc']

end ExactContacts.Marked
