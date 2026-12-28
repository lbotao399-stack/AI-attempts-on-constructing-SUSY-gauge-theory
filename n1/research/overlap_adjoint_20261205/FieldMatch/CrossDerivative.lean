import WaveVelocity
import OrderedDisplacement

/-!
# Derivative of the time-ordered product at a finite internal cutoff

The external generators combine with minus twice the middle
generator into two commutators with opposite signs. The complex
coefficient of the time derivative is fixed by Euclidean damping.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem velocity_algebra {G L U : Op H} (g : Commute G L) (u : Commute G U) (A B : Op H) :
    (L * G * A * U + L * A * (U * ((-2:ℂ) • G))) * B * L + L * A * U * B * (L * G) =
      L * ((G * A - A * G) * U * B) * L - L * (A * U * (G * B - B * G)) * L := by
  have k (X : Op H) : G * (U * X) = U * (G * X) := by rw [← mul_assoc,u.eq,mul_assoc]
  simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_assoc,k,g.eq]
  module

variable {J : JointSpectrum H}

theorem end_commutes (J : JointSpectrum H) (y : FourMomentum) (e : ℝ)
    {f : FourMomentum → ℂ} (h : BoundedSymbol f) (d : ℝ) :
    Commute (end_generator J y e) (J.read f * J.cut d) := by
  have a := speed_read J y e
  rw [← a.2]
  exact (J.borel_commute a.1 h).mul_right (J.cut_comm a.1 d)

variable {V τ : Type} [AddCommGroup V] [Module ℂ V] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L]
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    (C : MultipletChart Z₀ F) {d e : ℝ}

def euclideanD (F : PointMultiplet Z₀.fields.susy V τ) (y : FourMomentum) (v : V) :=
  (-Complex.I/2) • F.motionD (jointVector (y.1,0)) v - (1/2:ℂ) • F.motionD (spaceVector y.2) v

theorem velocity_field (v : V) (y : FourMomentum) (he : 0 ≤ e) :
    C.full (euclideanD F y v) e =
      end_generator J y e * C.full v e - C.full v e * end_generator J y e := by
  simp only [euclideanD,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,motion_action C he]
  have m (P : Op H) : bandTranslate P (C.full v e) =
      Complex.I • (P * C.full v e - C.full v e * P) := rfl
  rw [m,m]
  simp only [end_generator,smul_smul,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    neg_div,div_mul_eq_mul_div,neg_mul,Complex.I_mul_I]
  module

theorem cross_midpoint (v w : V) (x : FourMomentum) (d e : ℝ) :
    ordered_cross C v w x d e =
      end_left J x d * C.full v e * mid_wave J x e * C.full w e * end_left J x d := by
  have hw : J.cut e * C.full w e = C.full w e := by
    have hh := congrArg (J.cut e * ·) (nested_field C w (le_refl e))
    dsimp only at hh
    rw [← mul_assoc,← mul_assoc,J.nested le_rfl,nested_field C w le_rfl] at hh
    exact hh.symm
  rw [cross_expansion,show end_right J x d = end_left J x d from
    (J.cut_comm (external_bounded x d) d).symm.eq]
  simp only [mid_wave,mul_assoc,← mul_assoc (J.cut e) (C.full w e),hw]

theorem cut_derivative (v w : V) (x y : FourMomentum) (hx : 0 < x.1) (he : 0 ≤ e)
    (h : d ≤ e) :
    HasDerivAt (fun t : ℝ => ordered_cross C v w (x + t • y) d e)
      (ordered_cross C (euclideanD F y v) w x d e -
        ordered_cross C v (euclideanD F y w) x d e) 0 := by
  have a := external_deriv J y hx h
  have b := middle_deriv J y hx e
  have k := ((((a.mul_const (C.full v e)).mul b).mul_const (C.full w e)).mul a)
  simp only [zero_smul,add_zero] at k
  rw [velocity_algebra (L := end_left J x d) (U := mid_wave J x e) (end_commutes J y e (external_bounded x d) d)
    (end_commutes J y e (euclidean_bounded x) e),← velocity_field C v y he,
    ← velocity_field C w y he] at k
  simp only [cross_midpoint,mul_assoc] at k ⊢
  exact k

#print axioms XuGap.EnergyUnits.velocity_algebra
#print axioms XuGap.EnergyUnits.end_commutes
#print axioms XuGap.EnergyUnits.velocity_field
#print axioms XuGap.EnergyUnits.cross_midpoint
#print axioms XuGap.EnergyUnits.cut_derivative
end EnergyUnits
end XuGap
