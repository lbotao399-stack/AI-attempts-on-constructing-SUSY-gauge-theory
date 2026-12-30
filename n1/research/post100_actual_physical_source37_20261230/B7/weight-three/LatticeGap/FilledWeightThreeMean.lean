import LatticeGap.FilledWeightThreeDictionary
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact scalar centering for the actual selected weight-three carrier,
using one original U01 finite vacuum. Actual integrability and nonzero
vacuum are retained hypotheses, not an inferred signed conditioning. -/
noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
namespace LatticeGap.FilledWeightThreeMean
open FilledWeightThree
variable {n : ℕ} [NeZero n]

theorem berezin_empty (U : Config n) (m : ℝ) : berezin U m (1 : Obs n) = vacuum U m := by
  change Finsupp.linearCombination ℂ _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (1:Obs n)) = _
  rw [map_one, MonoidAlgebra.one_def]
  simp [fieldWord_empty]
  rw [← fieldWord_empty U m]
  congr 1
  funext j
  exact Fin.elim0 j

theorem berezin_scalar (U : Config n) (m : ℝ) (c : ℂ) :
    berezin U m (algebraMap ℂ (Obs n) c) = c * vacuum U m := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,berezin_empty,smul_eq_mul]

theorem actual_expect_add_scalar (β m : ℝ) (O : Config n → Obs n) (c : ℂ)
    (hO : Integrable (fun U => (gaugeDensity β U : ℂ) * berezin U m (O U)) (linkMeasure n))
    (hV : Integrable (fun U : Config n => (gaugeDensity β U : ℂ) * vacuum U m) (linkMeasure n))
    (hZ : denominator (n:=n) β m ≠ 0) :
    expect β m (fun U => O U + algebraMap ℂ (Obs n) c) = expect β m O + c := by
  unfold expect
  have he : (fun U => (gaugeDensity β U : ℂ) * berezin U m (O U + algebraMap ℂ (Obs n) c)) =
      fun U => (gaugeDensity β U : ℂ) * berezin U m (O U) +
        c * ((gaugeDensity β U : ℂ) * vacuum U m) := by
    funext U
    rw [map_add,berezin_scalar,mul_add]
    ring
  rw [he,integral_add hO (hV.const_mul c),integral_const_mul,add_div,mul_div_assoc]
  change _ + c * (denominator β m / denominator β m) = _
  rw [div_self hZ,mul_one]

/-- The exact prescribed scalar correction for the actual selected column.
The primary subtraction is not identified with its finite expectation. -/
theorem shifted_weight_three (a : ℝ) (ha : 0 < a) (U : Config n)
    (f : Site n → ℂ) (z : FilledWeightThree.PairIndex → ℂ) (s : ℂ) :
    centeredSmear a U f z - algebraMap ℂ (Obs n) s =
      ordinarySmear a U f z - algebraMap ℂ (Obs n) (s - smearContact a f z) := by
  rw [smear_identity a ha,map_sub]
  abel

/-- Finite mean-subtraction commutes with the genuine numerical internal
contact of the selected weight-three field on the SAME U01 vacuum. -/
theorem actual_mean_centered (a : ℝ) (ha : 0 < a) (β m : ℝ)
    (f : Site n → ℂ) (z : FilledWeightThree.PairIndex → ℂ) (U : Config n)
    (hO : Integrable (fun V => (gaugeDensity β V : ℂ) * berezin V m (ordinarySmear a V f z))
      (linkMeasure n))
    (hV : Integrable (fun V : Config n => (gaugeDensity β V : ℂ) * vacuum V m) (linkMeasure n))
    (hZ : denominator (n:=n) β m ≠ 0) :
    centeredSmear a U f z - algebraMap ℂ (Obs n)
      (expect β m (fun V => centeredSmear a V f z)) =
    ordinarySmear a U f z - algebraMap ℂ (Obs n)
      (expect β m (fun V => ordinarySmear a V f z)) := by
  have hfun : (fun V : Config n => centeredSmear a V f z) =
      fun V => ordinarySmear a V f z + algebraMap ℂ (Obs n) (smearContact a f z) := by
    funext V
    exact smear_identity a ha V f z
  rw [smear_identity a ha U,hfun,actual_expect_add_scalar β m _ _ hO hV hZ,map_add]
  abel

#print axioms berezin_empty
#print axioms berezin_scalar
#print axioms actual_expect_add_scalar
#print axioms shifted_weight_three
#print axioms actual_mean_centered
end LatticeGap.FilledWeightThreeMean
end
