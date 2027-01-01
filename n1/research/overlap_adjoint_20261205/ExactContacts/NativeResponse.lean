import ExactContacts.NativeMarks
import ExactContacts.FoldedProfile
import ExactContacts.Pair

/-!
# The Fock numerator for arbitrary nonnegative separated tests

The measured functions are the original tests on the full cover.
The coefficient in the native chart is exactly the prescribed
renormalization factor times the spacing.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open scoped ComplexOrder
open MeasureTheory

variable {P : Programme} {X : Auxiliary P} {f g : GoT.Test}
    (s : Profiles X.d f g) (i N : ℕ)
include s

theorem no_same_site (x : Site (X.size N)) :
    cell X.d f (unitSite x) * cell X.d g (unitSite x) = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero,Complex.ofReal_mul,← unit_site,cell_samples s.left X N,
    cell_samples s.right X N,Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_contra t
  have q := (mul_ne_zero_iff.mp t)
  exact supports X s.sep q.1 q.2 (by rw [fold_copy,fold_copy])

omit s in
def nativePair (X : Auxiliary P) (i N : ℕ) (f g : GoT.Test) (U : Config (X.size N)) :=
  barePair (plusKet (X.size N)) (fineKet U)
    (fun x => cell X.d f (unitSite x)) (fun x => cell X.d g (unitSite x)) (X.Z i N * P.tr.a N)

theorem native_sample {U : Config (X.size N)}
    (t : twistedGauge (P.tr.β i N) U ≠ 0) :
    nativePair X i N f g U =
      (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) * gaussian (charge * Magnetic.overlap U)
        (weighted X N f * weighted X N g) := by
  rw [nativePair,response (X.lattice N).even t _ _ _ (no_same_site s N),Complex.ofReal_pow,
    weighted_cell s.left,weighted_cell s.right]

theorem native_density (U : Config (X.size N)) :
    (twistedGauge (P.tr.β i N) U : ℂ) * nativePair X i N f g U =
      (((X.Z i N * P.tr.a N)^2 : ℝ) : ℂ) * density X i N f g U := by
  by_cases h : twistedGauge (P.tr.β i N) U = 0
  · rw [density,← gauge_eq,h,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero]
  rw [native_sample s i N h,density,gauge_eq,mul_left_comm]

theorem native_numerator (a : 2*X.d ≤ P.tr.side i) :
    MagneticVacuum.numerator X i N (f,g) =
      ∫ U, (twistedGauge (P.tr.β i N) U : ℂ) * nativePair X i N f g U ∂linkMeasure (X.size N) := by
  rw [numerator_aligned N (aligned_pair X a) s.sep]
  exact integral_congr_ae (.of_forall fun U =>
    (density_eq X i N f g U).trans (native_density s i N U).symm)

end ExactContacts.Marked
