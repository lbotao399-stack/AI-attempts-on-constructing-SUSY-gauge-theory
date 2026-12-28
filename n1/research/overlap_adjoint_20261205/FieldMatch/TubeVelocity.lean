import TubePaths

/-! # The derivative of the Pauli pullback on all four real coordinates -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



open Matrix
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable [MeasurableSpace G] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {g : G}

def spinGridStar : SpinGrid →L[ℝ] SpinGrid :=
  LinearMap.toContinuousLinearMap {
    toFun A := (A : Mat2)ᴴ
    map_add' := fun A B => Matrix.conjTranspose_add (A : Mat2) (B : Mat2)
    map_smul' := by
      intro c A
      change (c • (A : Mat2))ᴴ = c • (A : Mat2)ᴴ
      rw [conjTranspose_smul,star_trivial] }

def spinCartesian : SpinGrid →L[ℝ] Momentum :=
  coordinates.symm.toContinuousLinearMap.comp (LinearMap.toContinuousLinearMap {
    toFun A := Compose.cartesian (A : Mat2)
    map_add' := by
      intro A B
      funext i
      fin_cases i <;> simp [Compose.cartesian] <;> ring
    map_smul' := by
      intro c A
      funext i
      fin_cases i <;> simp [Compose.cartesian,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring })

def spinBlock (A : SpinGrid) : Mat2 := A

def spinVelocity (A : SpinGrid) (v : Momentum) :=
  spinCartesian ((A : Mat2)ᴴ * pauli (coordinates v) + pauli (coordinates v) * spinBlock A)

theorem spin_coordinates_deriv (a b c : ℂ) (v : Momentum) :
    HasDerivAt (fun t => spinCoordinates (spinArc a b c t) v)
      (spinVelocity (spinSlope a b c) v) 0 := by
  let P : SpinGrid := pauli (coordinates v)
  let m := fun t => spinGrid (spinArc a b c t)
  have h := spin_arc_deriv a b c
  have l := (spinGridMul.flip P).hasFDerivAt.comp_hasDerivAt 0
    (spinGridStar.hasFDerivAt.comp_hasDerivAt 0 h)
  have u := (spinGridMul.hasFDerivAt.comp_hasDerivAt 0 l).clm_apply h
  have g := spinCartesian.hasFDerivAt.comp_hasDerivAt 0 u
  have e : spinGridMul (spinGridMul (spinGridStar (spinSlope a b c)) P) (m 0) +
      spinGridMul (spinGridMul (spinGridStar (m 0)) P) (spinSlope a b c) =
      ((spinSlope a b c : Mat2)ᴴ * pauli (coordinates v) +
        pauli (coordinates v) * spinBlock (spinSlope a b c) : Mat2) := by
    unfold m
    rw [spin_arc_start]
    change (spinSlope a b c : Mat2)ᴴ * pauli (coordinates v) * (↑(1 : SL2) : Mat2) +
      (↑(1 : SL2) : Mat2)ᴴ * pauli (coordinates v) * spinBlock (spinSlope a b c) = _
    rw [SpecialLinearGroup.coe_one,conjTranspose_one,Matrix.mul_one,Matrix.one_mul]
  change HasDerivAt (fun t => spinCartesian
    (spinGridMul (spinGridMul (spinGridStar (m t)) P) (m t)))
    (spinCartesian (spinGridMul (spinGridMul (spinGridStar (spinSlope a b c)) P) (m 0) +
      spinGridMul (spinGridMul (spinGridStar (m 0)) P) (spinSlope a b c))) 0 at g
  rw [e] at g
  exact g

def tubeVelocity (A : SpinGrid) (t : ℝ) (v : Momentum) :=
  (-(Real.exp (-t) : ℂ)) • (tubePair (spinVelocity A (tubeTime v)) +
    Complex.I • tubePair (spinVelocity A (tubeSpace v)))

theorem tube_pull_deriv (a b c : ℂ) (t : ℝ) (v : Momentum) :
    HasDerivAt (fun s => tubePull (spinArc a b c s) t v)
      (tubeVelocity (spinSlope a b c) t v) 0 := by
  have h (w : Momentum) := tubePair.hasFDerivAt.comp_hasDerivAt 0
    (spin_coordinates_deriv a b c w)
  exact ((h (tubeTime v)).add ((h (tubeSpace v)).const_smul Complex.I)).const_smul _

#print axioms XuGap.EnergyUnits.spin_coordinates_deriv
#print axioms XuGap.EnergyUnits.tube_pull_deriv

end EnergyUnits
end XuGap
