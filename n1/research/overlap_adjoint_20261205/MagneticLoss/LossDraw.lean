import LossSquare

/-!
# Local traces of the actual coupled tag and link measure at one held field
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
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
variable {D : Layer n m} {x : Density n} {r ρ : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}

theorem areaProbe.positive (F G : Set (Site n)) {a : State n} (p : pairCone a) :
    0 ≤ areaProbe F G a := sumProbe.nonneg p (plus_region F) (plus_region G)

def densityAt (x : Density n) (F G : Set (Site n)) (U : Config n) :=
  areaProbe F G (x.v U)

theorem densityAt.meas (x : Density n) (F G : Set (Site n)) :
    Measurable (densityAt x F G) :=
  ((areaProbe F G).continuous.comp_stronglyMeasurable x.meas).measurable

theorem densityAt.int (x : Density n) (F G : Set (Site n)) :
    Integrable (densityAt x F G) (linkMeasure n) :=
  (areaProbe F G).integrable_comp x.int

def areaMass (x : Density n) (F G : Set (Site n)) := ∫ U, densityAt x F G U ∂linkMeasure n

theorem areaMass.positive (F G : Set (Site n)) (p : ∀ U, pairCone (x.v U)) :
    0 ≤ areaMass x F G := integral_nonneg fun U => areaProbe.positive F G (p U)

variable [NeZero n] [NeZero m]

theorem areaProbe.pull (U : Config n) (h : spinRows (D.S U)) (H J : Set (Site m)) (a : State n) :
    areaProbe H J (D.act U a) = retained (D.S U) H J a := by
  simp only [areaProbe,retained,sumProbe,ContinuousLinearMap.sum_apply,taken]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    pairProbe.pull U h _ _ (plus_region H i) (plus_region J j) _

theorem Draw.area (d : Draw n m) (D : Layer n m) (h : ∀ U, spinRows (D.S U))
    (x : Density n) (H J : Set (Site m)) (U : Config n) (V : Config m) :
    areaProbe H J (d.sum D x U V) = ∑ j, d.mass j U V *
      retained (D.S (d.input j (U,V))) H J (x.v U) := by
  simp only [Draw.sum,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (areaProbe.pull _ (h _) _ _ _)

theorem Draw.area_held (d : Draw n m) (D : Layer n m) (x : Density n)
    (H J : Set (Site m)) (V : Config m) :
    densityAt (d.forward D x) H J V = ∫ U, areaProbe H J (d.sum D x U V) ∂linkMeasure n :=
  ((areaProbe H J).integral_comp_comm (d.at_held D x V)).symm

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.areaProbe.positive
#print axioms XuGap.MagneticGrid.Centered.densityAt.meas
#print axioms XuGap.MagneticGrid.Centered.densityAt.int
#print axioms XuGap.MagneticGrid.Centered.areaMass.positive
#print axioms XuGap.MagneticGrid.Centered.areaProbe.pull
#print axioms XuGap.MagneticGrid.Centered.Draw.area
#print axioms XuGap.MagneticGrid.Centered.Draw.area_held

/-!
# The exact integrated defect, at a prescribed field and after Haar integration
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
variable {u v : Fields n}

open MeasureTheory Filter Topology Matrix
open scoped ENNReal
attribute [local instance] Choices.finite
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by
  unfold linkMeasure; infer_instance
variable [NeZero n] [NeZero m]
variable {d : Draw n m} {D : Layer n m} {x : Density n} {r ρ : ℝ}
    {F G : Set (Site n)} {H J : Set (Site m)}
def Draw.discard (d : Draw n m) (D : Layer n m) (x : Density n) (r : ℝ)
    (F G : Set (Site n)) (H J : Set (Site m)) (U : Config n) (V : Config m) :=
  r^2 * (densityAt x F G U * d.bond.read U V) - areaProbe H J (d.sum D x U V)

theorem Draw.discard_sum (d : Draw n m) (D : Layer n m) (h : ∀ U, spinRows (D.S U))
    (x : Density n) (r : ℝ) (F G : Set (Site n)) (H J : Set (Site m))
    (U : Config n) (V : Config m) :
    d.discard D x r F G H J U V =
      ∑ t, d.mass t U V *
        (r^2 * densityAt x F G U - retained (D.S (d.input t (U,V))) H J (x.v U)) := by
  rw [discard,d.area D h]
  change r^2 * (densityAt x F G U * ∑ t, d.mass t U V) - _ = _
  simp only [mul_sub,mul_comm (d.mass _ _ _) (r^2 * _),sum_sub_distrib,←sum_mul,←Finset.mul_sum]
  rw [mul_assoc]

theorem Draw.discard_integrable (d : Draw n m) (D : Layer n m)
    (x : Density n) (r : ℝ) (F G : Set (Site n)) (H J : Set (Site m)) (V : Config m) :
    Integrable (fun U => d.discard D x r F G H J U V) (linkMeasure n) :=
  ((d.P.held_int d.hy (densityAt.int x F G) V).const_mul _).sub
    ((areaProbe H J).integrable_comp (d.at_held D x V))

theorem Draw.discard_held (d : Draw n m) (D : Layer n m)
    (x : Density n) (r : ℝ) (F G : Set (Site n)) (H J : Set (Site m)) (V : Config m) :
    (∫ U, d.discard D x r F G H J U V ∂linkMeasure n) =
      r^2 * d.bond.out (densityAt x F G) V - densityAt (d.forward D x) H J V := by
  rw [d.area_held]
  unfold discard Bond.out Draw.bond
  rw [integral_sub ((d.P.held_int d.hy (densityAt.int x F G) V).const_mul _)
    ((areaProbe H J).integrable_comp (d.at_held D x V)),integral_const_mul]

theorem Draw.discard_total (d : Draw n m) (D : Layer n m)
    (x : Density n) (r : ℝ) (F G : Set (Site n)) (H J : Set (Site m)) :
    (∫ V, ∫ U, d.discard D x r F G H J U V ∂linkMeasure n ∂linkMeasure m) =
      r^2 * areaMass x F G - areaMass (d.forward D x) H J := by
  simp_rw [d.discard_held]
  rw [integral_sub ((out_integrable d.bond (densityAt.meas x F G)
    (densityAt.int x F G)).const_mul _) (densityAt.int _ _ _),integral_const_mul,
    out_mass _ (densityAt.meas _ _ _) (densityAt.int _ _ _)]
  rfl

end Centered
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.Centered.Draw.discard_sum
#print axioms XuGap.MagneticGrid.Centered.Draw.discard_integrable
#print axioms XuGap.MagneticGrid.Centered.Draw.discard_held
#print axioms XuGap.MagneticGrid.Centered.Draw.discard_total
