import XuGap.HarmonicPath
import XuGap.DottedDiagonal

/-!
# The physical little group in the original spin frame

Use the inverse of the forward boost at each rapidity and
return by the rotation that aligned the spinor.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)


def RestAxes.returnBoost (t : ℝ) := r.rot⁻¹ * ((B.forward t)⁻¹ * r.rot)

theorem RestAxes.return_act (t : ℝ) (a : V) :
    R.act (r.returnBoost t) a = r.localAct R t a := by
  simp only [returnBoost,map_mul,Module.End.mul_apply]
  rfl

theorem boostFactor_exp (t j : ℝ) :
    boostFactor (Real.exp t) j = (Real.exp (t*j):ℂ)⁻¹ := by
  rw [boostFactor,one_div,← Real.exp_neg,Real.log_exp,neg_mul,Real.exp_neg,Complex.ofReal_inv]

theorem SpinKinematics.backward (B : SpinKinematics Z.action) (t : ℝ) :
    B.matrix (B.forward t)⁻¹ = longSpin (boostFactor (Real.exp t) (1/2)) := by
  rw [B.inverse_forward,boostFactor_exp,show t*(1/2) = t/2 by ring]

theorem RestAxes.return_left (t : ℝ) :
    boostFactor (Real.exp t) (1/2) • B.matrix (r.returnBoost t) u = u := by
  rw [returnBoost,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    B.backward,r.first,(longSpin_standard _).1,map_smul,smul_inv_smul₀ (boostFactor_ne _ _)]
  exact r.reverse 0

theorem RestAxes.return_right (t : ℝ) :
    dottedMap (B.matrix (r.returnBoost t)) (oppositeColumn u) =
      boostFactor (Real.exp t) (1/2) • oppositeColumn u := by
  have a : B.matrix r.rot (conj (oppositeColumn u)) = spinUnit 1 := r.align 1
  have b : B.matrix r.rot⁻¹ (spinUnit 1) = conj (oppositeColumn u) := r.reverse 1
  change conj (B.matrix (r.returnBoost t) (conj (oppositeColumn u))) = _
  rw [returnBoost,map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
    B.backward,a,(longSpin_standard _).2,map_smul,b]
  ext i
  simp [boostFactor_conj]

#print axioms XuGap.RestAxes.return_act
#print axioms XuGap.boostFactor_exp
#print axioms XuGap.SpinKinematics.backward
#print axioms XuGap.RestAxes.return_left
#print axioms XuGap.RestAxes.return_right

end XuGap
