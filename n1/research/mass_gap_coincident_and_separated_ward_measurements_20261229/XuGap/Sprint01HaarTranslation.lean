import XuGap.Sprint01PhysicalWard
import XuGap.Sprint01LinkVariation
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The two ends of a site variation preserve the actual Haar product

The forward link is multiplied on the left, the incoming link on the
right. This keeps the adjoint transport in the incoming derivative.
The collar belongs to the differentiated integrand.
-/
noncomputable section
namespace XuGap.Sprint01
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01

theorem rightHaar : Measure.IsMulRightInvariant gaugeHaar := by
  constructor
  intro v
  letI : IsProbabilityMeasure (Measure.map (· * v) gaugeHaar) := by
    constructor
    rw [Measure.map_apply (measurable_mul_const v) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  exact XuGap.ActualSU2HaarU01.haar_unique _

variable {n : ℕ}

theorem translateLinks (L R : Config n) (F : Config n → ℂ) :
    (∫ U, F (L * U * R) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  letI : Measure.IsMulRightInvariant gaugeHaar := rightHaar
  unfold linkMeasure
  exact (integral_mul_left_eq_self (fun U => F (U * R)) L).trans
    (integral_mul_right_eq_self F R)

variable [NeZero n]

def retreat (x : Site n) (μ : Fin 4) : Site n :=
  (if μ=0 then x.1-1 else x.1,
   if μ=1 then x.2.1-1 else x.2.1,
   if μ=2 then x.2.2.1-1 else x.2.2.1,
   if μ=3 then x.2.2.2-1 else x.2.2.2)

def sitePerm (n : ℕ) [NeZero n] (μ : Fin 4) : Equiv.Perm (Site n) where
  toFun x := advance x μ
  invFun x := retreat x μ
  left_inv x := by fin_cases μ <;> simp [advance, retreat]
  right_inv x := by fin_cases μ <;> simp [advance, retreat]

def turn (x : Site n) (ν : Fin 4) (v : SU2) (U : Config n) : Config n :=
  (Pi.mulSingle (x,ν) v : Config n) * U * (Pi.mulSingle (retreat x ν,ν) v : Config n)

theorem turnIdentity (x : Site n) (ν : Fin 4) (U : Config n) : turn x ν 1 U = U := by
  simp [turn]

theorem turnIntegral (x : Site n) (ν : Fin 4) (v : SU2) (F : Config n → ℂ) :
    (∫ U, F (turn x ν v U) ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n :=
  translateLinks _ _ F

/-- The exact AP difference on the pinned slot geometry. -/
def apShift (a : ℂ) (f : Site n → ℂ) (J : Fin 4 → Site n → ℂ) :=
  shifted (sitePerm n) (fun μ x => spinSeam x μ) a f J

theorem apProfile (a : ℂ) (f : Site n → ℂ) (df J : Fin 4 → Site n → ℂ) :
    apShift a f J + a^4 * (∑ μ, ∑ x, a * df μ x * J μ x) =
      a^4 * ∑ μ, ∑ x, (a * df μ x -
        (spinSeam x μ * f (advance x μ) -
          spinSeam (retreat x μ) μ * f (retreat x μ)) / 2) * J μ x :=
  shiftedDefect (sitePerm n) (fun μ x => spinSeam x μ) a f df J

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.rightHaar
#print axioms XuGap.Sprint01.translateLinks
#print axioms XuGap.Sprint01.retreat
#print axioms XuGap.Sprint01.sitePerm
#print axioms XuGap.Sprint01.turn
#print axioms XuGap.Sprint01.turnIdentity
#print axioms XuGap.Sprint01.turnIntegral
#print axioms XuGap.Sprint01.apShift
#print axioms XuGap.Sprint01.apProfile
