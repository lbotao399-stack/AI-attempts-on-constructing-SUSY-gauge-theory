import ExactContacts.ChiralError
import ExactContacts.SampleCap

/-!
# Continuous gauge-weighted determinant probes across every rank change
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

def boostedDensity (β z : ℝ) {k : ℕ} (l : Fin k → Slot n) (U : Config n) :=
  twistedGauge β U * boostedVac (Magnetic.overlap U) z l

def differenceDensity (β z : ℝ) (p q : Point n) (U : Config n) :=
  twistedGauge β U * chiralDifference (Magnetic.overlap U) z p q

variable (β z : ℝ) {k : ℕ}

theorem boosted_cont (l : Fin k → Slot n) : Continuous (boostedDensity β z l) := by
  let A (U : Config n) := -charge * LatticeDag.Periodic.extension U 0
  have t : Continuous A := continuous_const.mul (LatticeDag.Periodic.extension_continuous 0)
  have e : Continuous (fun U => oneSided (A U) (boosted z l)) :=
    t.add (continuous_const.mul (continuous_const.sub t))
  refine ((LatticeDag.Periodic.gaugeDensity_continuous β).mul
    e.matrix_det.norm.sqrt).congr fun U => ?_
  change Magnetic.gaugeDensity β U * magnitude (oneSided (A U) (boosted z l)) = _
  rw [boostedDensity,gauge_eq]
  by_cases a : Magnetic.gaugeDensity β U = 0
  · rw [a,zero_mul,zero_mul]
  have h : A U = Magnetic.overlap U := by
    unfold A
    rw [
      LatticeDag.Periodic.extension_eq a,majorana_zero,←mul_assoc,charge_inverse,one_mul]
  rw [h]
  rfl

theorem difference_formula (p q : Point n) :
    differenceDensity β z p q = fun U =>
      boostedDensity β z (doubleRows p q) U - boostedDensity β z (singleRows p) U -
      boostedDensity β z (singleRows q) U + boostedDensity β z Fin.elim0 U := by
  funext U
  simp only [differenceDensity,boostedDensity,chiralDifference,mul_add,mul_sub]

theorem difference_cont (p q : Point n) :
    Continuous (differenceDensity β z p q) := by
  rw [difference_formula]
  exact (((boosted_cont _ _ _).sub (boosted_cont _ _ _)).sub (boosted_cont _ _ _)).add
    (boosted_cont _ _ _)

theorem difference_integrable (p q : Point n) :
    Integrable (differenceDensity β z p q) (linkMeasure n) := by
  letI : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  exact (difference_cont _ _ _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end ExactContacts.Marked
