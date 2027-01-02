import BareBound.Mass
import XuGap.ActualU2OriginalDenominator

/-! The real, undivided vacuum law uses the same charge orientation at mass zero and along the positive mass interval. The two branches are kept separate at a singular configuration. -/
namespace XuGap.BareBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 MeasureTheory
open ActualU2ChargeOrientation ActualU2GaugeMass ActualU2VacuumSign
open ActualU2EndpointBridge ActualU2FlatInvertibility
open WeightedTree (partition)
variable {n : ℕ} [NeZero n] (β m : ℝ) (U : Config n)

theorem vacuum_integrable : Integrable (partition β m) (linkMeasure n) := by
  have e := bounded β m (fun (_ : Config n) (i : Fin 0) => Fin.elim0 i)
    (B:=fun _ => 0) (fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (majorana m)
  simp only [fieldWord_empty] at e
  exact e

theorem vacuum_real : (partition β m U).im = 0 := by
  rw [partition,Complex.im_ofReal_mul]
  rcases eq_or_ne (gaugeDensity β U) 0 with a|a
  · rw [a,zero_mul]
  rw [vacuum_im_zero β U a,mul_zero]

theorem vacuum_cast : ((partition β m U).re : ℂ) = partition β m U := by
  apply Complex.ext
  · rfl
  exact (vacuum_real β m U).symm

theorem vacuum_positive (g : 2 ≤ n) (e : Even n) (h : 0 < m) (hm : m ≤ 1)
    (a : gaugeDensity β U ≠ 0) : 0 < (partition β m U).re := by
  rw [partition,Complex.re_ofReal_mul]
  exact mul_pos (lt_of_le_of_ne (gauge_density_nonnegative β U) (Ne.symm a))
    (actual_pointwise_massive_positive ⟨n,g,e⟩ β U a m h hm)

theorem vacuum_nonneg (g : 2 ≤ n) (e : Even n) (h : 0 ≤ m) (hm : m ≤ 1) :
    0 ≤ (partition β m U).re := by
  rcases eq_or_ne (gaugeDensity β U) 0 with a|a
  · simp [partition,a]
  rcases h.eq_or_lt with h|h
  · subst m
    rw [partition,Complex.re_ofReal_mul]
    exact mul_nonneg (gauge_density_nonnegative β U)
      (actual_pointwise_massless_nonnegative ⟨n,g,e⟩ β U a)
  exact (vacuum_positive β m U g e h hm a).le

theorem denominator_cast : ((denominator (n:=n) β m).re : ℂ) = denominator (n:=n) β m := by
  have hi := vacuum_integrable (n:=n) β m
  change ((Complex.reCLM (∫ U, partition β m U ∂linkMeasure n)) : ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm hi,← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall (vacuum_cast β m))

end
end XuGap.BareBound
#print axioms XuGap.BareBound.vacuum_integrable
#print axioms XuGap.BareBound.vacuum_real
#print axioms XuGap.BareBound.vacuum_cast
#print axioms XuGap.BareBound.vacuum_positive
#print axioms XuGap.BareBound.vacuum_nonneg
#print axioms XuGap.BareBound.denominator_cast
