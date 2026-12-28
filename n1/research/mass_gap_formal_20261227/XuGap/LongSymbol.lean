import XuGap.LongSpin

/-!
# The four entries of the boosted Pauli symbol
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {g : Λ} {u v : WeylPair} {x k : Momentum} {E : ℝ}

theorem longSpin_pair (h : 0 < E) (k : Momentum) (u z : WeylPair) :
    momentumPair (jointVector (forwardBoost E k)) u z =
      momentumPair k (longSpin (boostFactor E (1/2))⁻¹ u)
        (longSpin (boostFactor E (1/2))⁻¹ z) := by
  have a : (boostTime E k : ℂ) + (boostSpace E k 2 : ℂ) =
      ((k 0:ℂ)+k 3)/(E:ℂ) := by exact_mod_cast (boost_light E k).1
  have b : (boostTime E k : ℂ) - (boostSpace E k 2 : ℂ) =
      (E:ℂ)*((k 0:ℂ)-k 3) := by exact_mod_cast (boost_light E k).2
  have c : (E:ℂ) = (boostFactor E (1/2)^2)⁻¹ := by rw [boostFactor_half_sq h,inv_inv]
  rw [momentumPair_apply,momentumPair_apply,spinSymbol]
  change u 0 * (((boostTime E k:ℂ)+boostSpace E k 2)*z 0 +
    ((k 1:ℂ)-Complex.I*k 2)*z 1) + u 1 * (((k 1:ℂ)+Complex.I*k 2)*z 0 +
    ((boostTime E k:ℂ)-boostSpace E k 2)*z 1) = _
  rw [a,b,c]
  simp [spinSymbol,longSpin]
  have e := boostFactor_ne E (1/2)
  field_simp
  ring

theorem SpinKinematics.longitudinal_action (h : 0 < E) (hg : B.matrix g = longSpin (boostFactor E (1/2)))
    (k : Momentum) : Z.action.momentum g (splitPosition k) = forwardBoost E k := by
  have e : Z.action.onMomenta g k = jointVector (forwardBoost E k) := by
    apply momentumPair_ext
    intro u z
    rw [longSpin_pair h]
    let a := boostFactor E (1/2)
    have t := B.dual g k (longSpin a⁻¹ u) (longSpin a⁻¹ z)
    rw [hg,longSpin_dotted (boostFactor_conj _ _),longSpin_cancel (boostFactor_ne _ _),
      longSpin_cancel (boostFactor_ne _ _)] at t
    exact t
  change jointVector (Z.action.momentum g (splitPosition k)) = _ at e
  exact (split_joint _).symm.trans ((congrArg splitPosition e).trans (split_joint _))

#print axioms XuGap.longSpin_pair
#print axioms XuGap.SpinKinematics.longitudinal_action

end XuGap
