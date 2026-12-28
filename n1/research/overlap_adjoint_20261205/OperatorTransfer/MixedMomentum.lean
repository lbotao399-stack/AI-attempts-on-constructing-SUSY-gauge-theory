import CoordinateTransfer

/-!
# Mixed charge identity for the transverse entry

The charge in the first line is undotted, the one in the
companion line is dotted. The coordinate in the transfer test is
therefore the 01 entry, with its own sign of the imaginary part.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose UniformGradient
variable {g : Generators m} {φ : Grading s} {z : Z} {v : ℂ} {I : Finset UniformGradient.Chart}
    {ρ u M R : ℝ} {d : ℕ} {W : ℕ → Ops D}


open SpatialInsertion
variable {t b : ℝ} {y : Z} {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}

def transverseCoefficients (z : Z) (i : Fin 4) :=
  transverse z (UniformGradient.axis i)

theorem transverse_expand (z : Z) (k : Momentum) :
    (∑ i, transverseCoefficients z i * (k i : ℂ)) = transverse z k := by
  simp [Fin.sum_univ_four,transverseCoefficients,transverse,UniformGradient.axis,
    EuclideanSpace.single_apply,symbol]
  ring

theorem mixed_momentum (q : Charges g φ) (hd : det z (perp z) = 1) (he : 0 ≤ e) :
    let S := rayAlgebra q.physical hd
    let R := rayAlgebra q.physical (companion_det hd)
    S.cutQ q.cut he 0 * R.cutBar q.cut he 0 + R.cutBar q.cut he 0 * S.cutQ q.cut he 0 =
      (2:ℂ) • cutLinear g he (transverseCoefficients z) := by
  intro S R
  have eq : R.cutBar q.cut he 0 = S.cutBar q.cut he 1 := rfl
  rw [eq]
  ext x
  rw [S.cut_mixed,ContinuousLinearMap.smul_apply]
  apply congrArg (fun u : H => (2:ℂ) • u)
  have h : bispinor S.P 0 1 =
      ∑ i, transverseCoefficients z i • q.physical.P i := by
    rw [show bispinor S.P 0 1 = mixedRay q.physical z (perp z) from
      ray_bispinor q.physical hd 0 1]
    simp [Fin.sum_univ_four,transverseCoefficients,transverse,UniformGradient.axis,
      EuclideanSpace.single_apply,symbol,bar,mixedRay,rowGenerator,bispinor]
    module
  rw [h]
  simp only [cutLinear,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum]
  rfl

theorem transverse_slot (g : Generators m) (hd : det z (perp z) = 1)
    (he : 0 < e) (ht : 0 < t) (f : CompactTransfer) (B : OpH) :
    let X := operatorTest m e (pullTest (zoom hd he ht) f) B
    let C := cutLinear g he.le (transverseCoefficients z)
    C * X - X * C =
      (↑(e*t^4):ℂ) • operatorTest m e (pullTest (zoom hd he ht) (weightedTest f middle)) B := by
  dsimp only
  rw [linear_transfer g he,← transfer_line,← map_smul (transferLine m e B) (↑(e*t^4):ℂ)]
  apply congrArg (transferLine m e B)
  funext k
  rw [transverse_expand]
  let u := zoom hd he ht k
  have h : transverse z k = (↑(e*t^4):ℂ) * middle u := by
    obtain ⟨_,a,b,_⟩ := zoom_slots hd he ht k
    change _ = (↑(e*t^4):ℂ) * ((u 1:ℂ) + Complex.I*u 2)
    conv_lhs => rw [← Complex.re_add_im (transverse z k),a,b]
    dsimp only [u]
    push_cast
    ring
  change f.f u * transverse z k = (↑(e*t^4):ℂ) * (f.f u * middle u)
  rw [h]
  ring

#print axioms XuGap.EnergyUnits.transverse_expand
#print axioms XuGap.EnergyUnits.mixed_momentum
#print axioms XuGap.EnergyUnits.transverse_slot
end EnergyUnits
end XuGap
