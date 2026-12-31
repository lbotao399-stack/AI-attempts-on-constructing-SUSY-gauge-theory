import BoundaryWords.PairScaleSite

/-! An exact relation between the full local charge sum and the real part of the ordered plus bilinear, with all contacts retained. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped BigOperators
variable {i j : Slot n}
open LatticeDag.Symmetry LatticeGap.Xi
variable {x : Site n} {a : ℝ} {α : Fin 4} {y : Fin 3}

def siteMean (β m : ℝ) (x : Site n) :=
  expect β m (fun _ : Config n => order (sitePair x))

theorem local_mean (he : Even n) (h : 0 < a) (β m : ℝ) (x : Site n) :
    siteMean β m x = ((4*a^3 * (pointValue a β m x plusRaw).re : ℝ):ℂ) := by
  have e : (a:ℂ)^3 * pointValue a β m x (plusRaw + LatticeDag.Symmetry.refl 1 plusRaw) =
      (1/2:ℂ) * siteMean β m x := by
    rw [pointValue,siteMean,← expect_smul,← expect_smul]
    congr 1
    funext U
    simp only [Pi.smul_apply,← map_smul, chiral_sum h]
  rw [point_add,point_mirror he,Complex.star_def,Complex.add_conj] at e
  push_cast at e ⊢
  linear_combination -2 * e

theorem site_mean_eq (he : Even n) (β m : ℝ) (x y : Site n) :
    siteMean β m x = siteMean β m y := by
  rw [local_mean he zero_lt_one,local_mean he zero_lt_one,point_site _ _ _ x y]

#print axioms BoundaryWords.siteMean
#print axioms BoundaryWords.local_mean
#print axioms BoundaryWords.site_mean_eq

end BoundaryWords
end
