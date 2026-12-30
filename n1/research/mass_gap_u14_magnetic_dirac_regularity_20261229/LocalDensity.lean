import Regularity.CapGrid
import FieldDensity

/-!
# Real gauge density and the original normalized magnetic response
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {s : Selection} {x y : CellSpace}

open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticFock947
variable {n K : ℕ} [NeZero n] {B R δ c D : ℝ} {a b : Vec} {h k : C(UnitBox,ℝ)}

variable {p : PatchChoice} {A : Config n} {β : ℝ}

variable {S : MagneticScales} {M : ℕ} {ρ Q : ℝ} {u : Micro S} {f g : Vec → ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (r : Micro S) : NeZero r.side := ⟨(micro_side r).ne'⟩

def localDensity (u : Micro S) (h k : C(UnitBox,ℝ)) (A : Config u.side) :=
  u.mass^2 * ∑ i : RootColor u.side, ∑ j : RootColor u.side,
    sampleBox u.side h i.1 * sampleBox u.side k j.1 * (pairCell u i j).density A

theorem localDensity_integrable (u : Micro S) (h k : C(UnitBox,ℝ)) :
    Integrable (localDensity u h k) (linkMeasure u.side) :=
  Integrable.const_mul (integrable_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j _ => (density_integrable (pairCell u i j)).const_mul _))) _

theorem localDensity_nonneg (u : Micro S) (r : ∀ x, 0 ≤ h x) (s : ∀ x, 0 ≤ k x)
    (A : Config u.side) : 0 ≤ localDensity u h k A :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (r _) (s _)) (density_nonneg (pairCell u i j) A))

theorem localDensity_eq (u : Micro S) (h k : C(UnitBox,ℝ)) (A : Config u.side) :
    localDensity u h k A = twistedGauge u.β A *
      (barePair (plusKet u.side) (fineKet A) (sampleBox u.side h) (sampleBox u.side k) u.mass).re := by
  rw [localDensity,reading_sum,Complex.ofReal_re,mul_left_comm (twistedGauge u.β A),
    Finset.mul_sum (a:=twistedGauge u.β A)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mul_left_comm _ _ _

theorem local_integral (u : Micro S) (h k : C(UnitBox,ℝ)) :
    (∫ A, localDensity u h k A ∂linkMeasure u.side) =
      u.mass^2 * cellSum u (fun i j => sampleBox u.side h i.1 * sampleBox u.side k j.1) := by
  rw [←integrate_cells,←integral_const_mul]
  rfl

theorem local_quotient (e : Even u.side) (l : Continuous f) (r : Continuous g) :
    normalizedMass u f g =
      (((∫ A, localDensity u (asProfile l) (asProfile r) A ∂linkMeasure u.side) /
       u.vac.integral : ℝ) : ℂ) := by
  rw [source_cells e,local_integral]
  rfl

#print axioms XuGap.MagneticGrid.Regularity.localDensity
#print axioms XuGap.MagneticGrid.Regularity.localDensity_integrable
#print axioms XuGap.MagneticGrid.Regularity.localDensity_nonneg
#print axioms XuGap.MagneticGrid.Regularity.localDensity_eq
#print axioms XuGap.MagneticGrid.Regularity.local_integral
#print axioms XuGap.MagneticGrid.Regularity.local_quotient

end XuGap.MagneticGrid.Regularity
