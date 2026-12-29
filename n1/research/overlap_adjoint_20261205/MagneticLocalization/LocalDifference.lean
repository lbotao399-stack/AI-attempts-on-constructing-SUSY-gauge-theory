import LocalEntry

/-!
# Both choices for each measured copy precede the integration
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

variable {H : Paths b.side S.n} {P Q T : record H}

def crossTotal (b : Micro S) {H : Paths b.side S.n} (P Q T : record H)
    (z : Config S.n × H.past) := ∑ i, ∑ j, crossDensity b P Q T i j z

def signedRows (b : Micro S) {H : Paths b.side S.n} (P Q : record H)
    (z : Config S.n × H.past) := crossTotal b P P P z - crossTotal b Q P P z -
      (crossTotal b P Q P z - crossTotal b Q Q P z)

theorem signed_formula (P Q : record H) (z : Config S.n × H.past) :
    signedRows b P Q z = 40 * (Real.exp (-b.u) * twistedGauge b.β (H.source z.1 z.2)) *
      defects (H.source z.1 z.2) (matrixRows P z.1 z.2) (matrixRows Q z.1 z.2)
        (matrixRows P z.1 z.2) := by
  simp only [signedRows,crossTotal,crossDensity,alongRow,defects,cross_sub,
    mul_sum,mul_sub,sum_sub_distrib]

theorem signed_positive (P Q : record H) (z : Config S.n × H.past) :
    0 ≤ signedRows b P Q z := by
  rw [signed_formula]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (mul_nonneg (Real.exp_pos _).le (gauge_positive _ _))) (defects_nn _ _ _ _)

variable [MeasurableSpace H.past]

def readingIntegral (b : Micro S) {H : Paths b.side S.n} [MeasurableSpace H.past]
    (a : historyLaw H) (P Q T : record H) := ∫ z, crossTotal b P Q T z ∂a.law

def signedIntegral (b : Micro S) {H : Paths b.side S.n} [MeasurableSpace H.past]
    (a : historyLaw H) (P Q : record H) :=
  readingIntegral b a P P P - readingIntegral b a Q P P -
    (readingIntegral b a P Q P - readingIntegral b a Q Q P)

theorem crossTotal_meas (a : historyLaw H) (p : seen P) (q : seen Q) (t : seen T) :
    StronglyMeasurable (crossTotal b P Q T) := by
  exact Finset.stronglyMeasurable_sum (f:=fun i z => ∑ j, crossDensity b P Q T i j z)
    univ fun i _ => Finset.stronglyMeasurable_sum (f:=crossDensity b P Q T i) univ
      fun j _ => crossDensity_meas a p q t i j

theorem crossTotal_int (a : historyLaw H) [IsFiniteMeasure a.law]
    (p : seen P) (q : seen Q) (t : seen T) (u : boundedRecord P)
    (v : boundedRecord Q) (w : boundedRecord T) : Integrable (crossTotal b P Q T) a.law :=
  integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    crossDensity_int a p q t u v w i j

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.signed_formula
#print axioms XuGap.MagneticGrid.Centered.signed_positive
#print axioms XuGap.MagneticGrid.Centered.crossTotal_meas
#print axioms XuGap.MagneticGrid.Centered.crossTotal_int

/-!
# The exact signed return to the positive history trace
-/
noncomputable section
open scoped InnerProductSpace BigOperators ComplexConjugate
open Finset Module Submodule
namespace XuGap.MagneticGrid
namespace Centered
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
variable {n m k : ℕ} {P : Submodule ℂ (Fields n)}
variable {x y f g u v w : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩

variable {H : Paths b.side S.n} [MeasurableSpace H.past] {P Q : record H}

theorem historyLaw.signed_rows (a : historyLaw H) [IsFiniteMeasure a.law]
    (p : seen P) (q : seen Q) (u : boundedRecord P) (v : boundedRecord Q) :
    Integrable (signedRows b P Q) a.law ∧
      (∫ z, signedRows b P Q z ∂a.law) = signedIntegral b a P Q := by
  have A := crossTotal_int a p p p u u u
  have B := crossTotal_int a q p p v u u
  have C := crossTotal_int a p q p u v u
  have D := crossTotal_int a q q p v v u
  refine ⟨(A.sub B).sub (C.sub D),?_⟩
  exact (integral_sub (A.sub B) (C.sub D)).trans
    (congrArg₂ (fun x y : ℝ => x-y) (integral_sub A B) (integral_sub C D))

theorem historyLaw.difference (a : historyLaw H) [IsFiniteMeasure a.law]
    (p : seen P) (q : seen Q) (u : boundedRecord P) (v : boundedRecord Q) (h : correct P) :
    H.integrate (observedLoss b H (matrixRows Q)) = ENNReal.ofReal (signedIntegral b a P Q) := by
  obtain ⟨i,e⟩ := a.signed_rows p q u v
  have m : StronglyMeasurable (signedRows b P Q) :=
    ((crossTotal_meas a p p p).sub (crossTotal_meas a q p p)).sub
      ((crossTotal_meas a p q p).sub (crossTotal_meas a q q p))
  rw [←e,ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall
    (signed_positive P Q)),a.exact m.measurable.ennreal_ofReal]
  apply congrArg H.integrate
  funext V z
  have f : H.rows V z = matrixRows P V z := funext (h.rows V z)
  rw [signed_formula,observedLoss,f]
  rfl

theorem historyLaw.trace (a : historyLaw H) [IsFiniteMeasure a.law]
    (p : seen P) (q : seen Q) (u : boundedRecord P) (v : boundedRecord Q) (h : correct P) :
    totalTrace b H P Q = ENNReal.ofReal (signedIntegral b a P Q) :=
  (total_exact P Q h).trans (a.difference p q u v h)

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.historyLaw.signed_rows
#print axioms XuGap.MagneticGrid.Centered.historyLaw.difference
#print axioms XuGap.MagneticGrid.Centered.historyLaw.trace
