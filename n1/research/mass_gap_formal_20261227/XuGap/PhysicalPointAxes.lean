import XuGap.SpinCentral

/-!
# A single spin action determines the boost, grading and axes of the collision
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

variable {r : RotationFields V}
    (slot : RotationSlot F r u (spinPartner (conj u))) (p : A.tensorFields)

include slot in
theorem SpinMultiplet.charge_shift (t : ℝ) (v : V) :
    r.q (A.act (B.labBoost hu t) v) =
      (Real.exp (t/2) : ℂ) • A.act (B.labBoost hu t) (r.q v) := by
  rw [slot.charge,A.right,(B.lab_dotted hu t).2]
  have m (x : WeylPair) (c : ℂ) : F.rightHook.q (c • x) = c • F.rightHook.q x :=
    map_smul (spinColumn F.rightHook.bar) c x
  rw [m,LinearMap.smul_apply,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]

include slot in
theorem SpinMultiplet.translation_shift (t : ℝ) (v : V) :
    A.act (B.labBoost hu t) (r.along u v) =
      (Real.exp t : ℂ) • r.along u (A.act (B.labBoost hu t) v) := by
  rw [slot.translation,slot.translation,A.derivative,B.lab_first hu,(B.lab_dotted hu t).1,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,← Complex.ofReal_mul,← Real.exp_add,
    add_halves]

include slot in
theorem SpinMultiplet.even_translation (v : V) :
    A.act B.central (r.along u v) = r.along u (A.act B.central v) := by
  rw [slot.translation,slot.translation,A.central_translation]

def SpinMultiplet.pointBoost (A : SpinMultiplet C B R) (hu : spinRay u 0 = 1)
    (slot : RotationSlot F r u (spinPartner (conj u))) (p : A.tensorFields) : PointBoost r.q where
  act := fun t => A.act (B.labBoost hu t)
  parity := A.act B.central
  invol := A.central_twice p
  odd v := by rw [slot.charge,A.central_right]
  commute t := A.central_commute p _
  shift := A.charge_shift hu slot
  spectrum := A.lab_weights hu p

def SpinMultiplet.pointAxes (A : SpinMultiplet C B R) (hu : spinRay u 0 = 1)
    (slot : RotationSlot F r u (spinPartner (conj u))) (p : A.tensorFields)
    (k : A.statistics) (d : B.chargeLaw) :
    PointAxes C (SpinKinematics.frame d hu) (A.pointBoost hu slot p) where
  rotate := A.act (B.rotateTo hu)
  even := k
  rotated _ := A.even_rotate p k _
  covariance E v := by
    have h := A.point (B.adapted hu E).g (A.act (B.labBoost hu (Real.log (1/(E:ℝ)))) v)
    rw [← Module.End.mul_apply,← map_mul,B.lab_cancel hu] at h
    exact h

include slot in
theorem SpinMultiplet.frame_weight (k : A.statistics) (d : B.chargeLaw) {v : V} {j : ℝ}
    (h : (A.pointBoost hu slot p).Weight j v) :
    (SpinKinematics.frame d hu).component C j v (A.act (B.rotateTo hu) v) :=
  (A.pointAxes hu slot p k d).component h

#print axioms XuGap.SpinMultiplet.charge_shift
#print axioms XuGap.SpinMultiplet.translation_shift
#print axioms XuGap.SpinMultiplet.even_translation
#print axioms XuGap.SpinMultiplet.frame_weight

end XuGap
