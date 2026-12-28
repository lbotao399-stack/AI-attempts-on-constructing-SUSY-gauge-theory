import LocalBounds.TensorOrbits
import LocalBounds.FieldColumns
import LocalBounds.RayAxes
/-! Build PointBoost on the actual right-handed charge.
The group action gives the central involution and the
finite tensor orbit gives the complete weight condition. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

theorem Compose.center_square : spinCenter * spinCenter = 1 := by
  apply Subtype.ext
  change ((spinCenter * spinCenter : SL2) : Mat2) = ((1 : SL2) : Mat2)
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_one]
  exact (neg_mul_neg (1 : Mat2) 1).trans (one_mul _)

theorem Compose.center_commute (r : SL2) : r * spinCenter = spinCenter * r := by
  apply Subtype.ext
  change ((r * spinCenter : SL2) : Mat2) = ((spinCenter * r : SL2) : Mat2)
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul]
  change (r : Mat2) * -(1 : Mat2) = -(1 : Mat2) * (r : Mat2)
  rw [mul_neg,neg_mul,mul_one,one_mul]

theorem Compose.column_scale (M : PointMultiplet q.physical V τ)
    (u : Z) (a : ℂ) (x : V) : D1.barz M (a • u) x = a • D1.barz M u x := by
  simp only [D1.barz,D1.mix,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    LinearMap.add_apply,LinearMap.smul_apply,mul_smul,smul_add]

theorem Compose.lab_charge (c : chargeColumns M A) (hz : direction z 0 = 1)
    (t : ℝ) (b : V) :
    D1.barz M (perp z) (A (labBoost z t) b) =
      (Real.exp (t/2) : ℂ) • A (labBoost z t) (D1.barz M (perp z) b) := by
  rw [column_right c,lab_boost_partner hz,column_scale,smul_smul,← Complex.ofReal_mul,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_smul]

def Compose.fieldBoost (c : chargeColumns M A) (poly : tensorOrbits A)
    (hz : direction z 0 = 1) : PointBoost (D1.barz M (perp z)) where
  act t := (A (labBoost z t)).toLinearMap
  parity := (A spinCenter).toLinearMap
  invol b := by
    change A spinCenter (A spinCenter b) = b
    rw [← LinearEquiv.mul_apply,← map_mul,center_square,map_one]
    rfl
  odd b := by
    change A spinCenter (D1.barz M (perp z) b) = -D1.barz M (perp z) (A spinCenter b)
    rw [column_right c,central_dotted,column_scale,neg_one_smul]
  commute t b := by
    change A (labBoost z t) (A spinCenter b) = A spinCenter (A (labBoost z t) b)
    rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← map_mul,← map_mul,center_commute]
  shift := lab_charge c hz
  spectrum := lab_spectrum poly hz

theorem Compose.boost_axes (c : chargeColumns M A) (poly : tensorOrbits A)
    (hz : direction z 0 = 1) : fieldAxes A z (fieldBoost c poly hz) := by
  refine ⟨fun _ => rfl,?_⟩
  intro e he b
  change A (labBoost z (Real.log e⁻¹)) b = _
  rw [labBoost,Real.log_inv,neg_neg,Real.exp_log he.1]

#print axioms XuGap.Compose.center_square
#print axioms XuGap.Compose.center_commute
#print axioms XuGap.Compose.column_scale
#print axioms XuGap.Compose.lab_charge
#print axioms XuGap.Compose.boost_axes
end XuGap
