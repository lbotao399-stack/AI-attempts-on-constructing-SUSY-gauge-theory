import XuGap.PointParity

/-!
# The inverse physical boost at the reference spin axis

Use exactly the lift employed for the comparison segment.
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

def SpinKinematics.forward (B : SpinKinematics Z.action) (t : ℝ) :=
  B.longLift (Real.exp (-t))

theorem SpinKinematics.forward_log (B : SpinKinematics Z.action) (e : GapScale) :
    B.forward (Real.log (1/(e:ℝ))) = B.longLift e := by
  rw [SpinKinematics.forward,Real.exp_neg,Real.exp_log (one_div_pos.mpr e.prop.1),
    one_div,inv_inv]

theorem SpinKinematics.forward_symbol (B : SpinKinematics Z.action) (t : ℝ) :
    B.matrix (B.forward t) = longSpin (Real.exp (t/2)) := by
  rw [SpinKinematics.forward,B.long_matrix,boostFactor,one_div,← Real.exp_neg,neg_neg,
    Real.log_exp,show t*(1/2) = t/2 by ring]

def PointLorentz.pull (R : PointLorentz C B) (t : ℝ) : Module.End ℂ V :=
  R.act (B.forward t)⁻¹

variable (R)

theorem PointLorentz.pull_charge (t : ℝ) (s : V) :
    F.rightHook.q (spinUnit 1) (R.pull t s) =
      (Real.exp (t/2) : ℂ) • R.pull t (F.rightHook.q (spinUnit 1) s) := by
  apply R.injective (B.forward t)
  rw [R.right,PointLorentz.pull,R.undo,map_smul,R.undo,B.forward_symbol,
    longSpin_dotted (Complex.conj_ofReal _),(longSpin_standard _).2,
    HookFrame.q_scale,LinearMap.smul_apply]

theorem PointLorentz.pull_momentum (t : ℝ) (s : V) :
    R.pull t (F.nullD (spinUnit 0) s) =
      (Real.exp t : ℂ) • F.nullD (spinUnit 0) (R.pull t s) := by
  have q : conj (spinUnit 0) = spinUnit 0 := by ext i; simp [spinUnit,Pi.single_apply]
  have k := Complex.ofReal_ne_zero.mpr (Real.exp_pos (t/2)).ne'
  apply R.injective (B.forward t)
  rw [PointLorentz.pull,R.undo,map_smul,F.null_translation,F.null_translation,
    R.translate,R.undo,B.forward_symbol,longSpin_dotted (Complex.conj_ofReal _),
    q,(longSpin_standard _).1,map_smul,map_smul,LinearMap.smul_apply,smul_smul,smul_smul]
  have e : (Real.exp t:ℂ) = (Real.exp (t/2):ℂ)*(Real.exp (t/2):ℂ) := by
    rw [← Complex.ofReal_mul,← Real.exp_add,show t/2+t/2 = t by ring]
  rw [e,show ((Real.exp (t/2):ℂ)*Real.exp (t/2)) *
    (Real.exp (t/2):ℂ)⁻¹*(Real.exp (t/2):ℂ)⁻¹ = 1 by field_simp,one_smul]

#print axioms XuGap.SpinKinematics.forward_log
#print axioms XuGap.SpinKinematics.forward_symbol
#print axioms XuGap.PointLorentz.pull_charge
#print axioms XuGap.PointLorentz.pull_momentum

end XuGap
