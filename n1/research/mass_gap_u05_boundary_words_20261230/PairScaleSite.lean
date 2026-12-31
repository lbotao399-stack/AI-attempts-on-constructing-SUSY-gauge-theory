import BoundaryWords.PairAtSite

/-! Recover the physical normalization of the bilinear and the factor from the two chiralities. -/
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

theorem letter_cancel (h : 0 < a) :
    (a:ℂ)^3 * (((a^(-(3:ℝ)/2):ℝ):ℂ) * ((a^(-(3:ℝ)/2):ℝ):ℂ)) = 1 := by
  rw [← Complex.ofReal_mul,← Real.rpow_add h,
    show -(3:ℝ)/2 + -(3:ℝ)/2 = -((3:ℕ):ℝ) by norm_num,
    Real.rpow_neg h.le,Real.rpow_natCast,Complex.ofReal_inv,Complex.ofReal_pow]
  exact mul_inv_cancel₀ (by positivity)

theorem chiral_sum (h : 0 < a) (U : Config n) (x : Site n) :
    (a:ℂ)^3 • polyAt a U x (plusRaw + LatticeDag.Symmetry.refl 1 plusRaw) =
      (1/2:ℂ) • sitePair x := by
  rw [opposite_expr,plus_expr,site_expr]
  simp only [map_add,map_smul,map_sum,map_sub,map_mul,physical_letter,smul_mul_smul_comm,
    smul_add,Finset.smul_sum,smul_sub]
  congr 1
  · exact Finset.sum_congr rfl fun y _ => by
      simp only [smul_smul,mul_left_comm ((a:ℂ)^3) (1/2:ℂ),letter_cancel h,mul_one]
  · exact Finset.sum_congr rfl fun y _ => by
      simp only [smul_smul,mul_left_comm ((a:ℂ)^3) (1/2:ℂ),letter_cancel h,mul_one]

#print axioms BoundaryWords.letter_cancel
#print axioms BoundaryWords.chiral_sum

end BoundaryWords
end
