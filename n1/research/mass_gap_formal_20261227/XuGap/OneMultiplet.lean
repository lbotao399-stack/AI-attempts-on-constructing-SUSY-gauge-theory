import XuGap.TurnCurl
import XuGap.IdentitySmear

/-!
# A single real multiplet for the exceptional curl, the flux and the scalar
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

variable {u : WeylPair} {T : Module.End ℂ V} {s one : V}
    (A : CurrentTurn F u T) (hu : spinRay u 0 = 1) (C : MultipletChart Z F)

def CurrentTurn.rotation (A : CurrentTurn F u T) (hu : spinRay u 0 = 1)
    (C : MultipletChart Z F) : RotationFields V :=
  (A.special hu C.anomaly_nonzero).fields (spinPartner_det (spinRay_conj_one u hu))
    C.anomaly_nonzero

theorem CurrentTurn.slot :
    RotationSlot F (A.rotation hu C) u (spinPartner (conj u)) := ⟨rfl, fun _ => rfl⟩

theorem CurrentTurn.moving (A : CurrentTurn F u T) (C : MultipletChart Z F)
    (hu : spinRay u 0 = 1) (hs : PointScalar F s) (x : Spatial) :
    spinRay (conj (spinPartner (conj u))) 0 = 1 ∧
    MovingSite F x u (spinPartner (conj u)) s (F.rayCurrent u)
      (F.oneForm (spaceVector x) (conj u))
      (F.movingPrimitive (spaceVector x) u (spinPartner (conj u)) (T F.Bstar)) :=
  hs.paired x hu (A.special hu C.anomaly_nonzero)

/-- Remove the same vacuum counterterm on all real tests. -/
theorem MultipletChart.subtractedScalar (C : MultipletChart Z F)
    (unit : ScalarIdentity F one) (c : ℂ)
    (a : ∀ f, c • F.smear f false one = (F.fz f).offset • 1) :
    PointScalar F (F.cX⁻¹ • (F.X - c • one)) := by
  constructor
  · intro t
    rw [map_smul,map_sub,map_smul,F.anomaly_parity t,unit.even t,smul_zero,
      sub_zero,smul_zero]
  intro t
  rw [map_smul,map_sub,map_smul,a,F.hX,if_neg (by decide : false ≠ true),
    anomaly,F.common,add_sub_cancel_right,inv_smul_smul₀ C.anomaly_nonzero]

#print axioms XuGap.CurrentTurn.slot
#print axioms XuGap.CurrentTurn.moving
#print axioms XuGap.MultipletChart.subtractedScalar

end XuGap
