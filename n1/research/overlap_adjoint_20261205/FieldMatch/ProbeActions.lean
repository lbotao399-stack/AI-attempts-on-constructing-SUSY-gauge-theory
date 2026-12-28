import DescendantWord

/-!
# Moving the two actions onto continuous linear functionals

The charge exchanges the parity components. The derivative preserves
each component. Both operations leave the external energy unchanged.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ one : V} {C : MultipletChart Z₀ F}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {l : Y →ₗ[ℂ] V}
    {y z : WeylPair} {R : RotationFields Y}

def BandTest.charge (Z₀ : ContinuumSector J L ι) (z : WeylPair) (j : BandTest H) :
    BandTest H :=
  ⟨j.d,j.nonneg,fun p => (j.probe (!p)).comp (bandAct (Z₀.spinBandBar j.d (conj z)) p)⟩

def BandTest.derivative (J : JointSpectrum H) (y : WeylPair) (i : Fin 2) (j : BandTest H) :
    BandTest H :=
  ⟨j.d,j.nonneg,fun p => (j.probe p).comp (bandTranslate (polar_moment J i y j.d))⟩

structure FrameCharges (F : PointMultiplet Z₀.fields.susy V τ) (l : Y →ₗ[ℂ] V)
    (R : RotationFields Y) (y z : WeylPair) : Prop where
  dotted : ∀ v, l (R.q v) = F.rightHook.q z (l v)
  other : ∀ v, l (R.q' v) = F.rightHook.q y (l v)
  undotted : ∀ i v, l (R.Q i v) = F.Q i (l v)

variable (a : FrameCharges F l R y z)

include a in
theorem FrameCharges.derivative (i : Fin 2) (v : Y) :
    l (R.p i v) = F.rightHook.p i y (l v) := by
  have h := congrArg l (R.q'Q i v)
  simp only [map_add,map_smul,a.other,a.undotted] at h
  exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0)
    (h.symm.trans (F.rightHook.polar_bracket y i (l v)))

include a in
theorem FrameCharges.constant (faith : band_separation C l) {e : Y} (he : l e = one)
    (k : ScalarIdentity F one) (i : Fin 2) : R.p i e = 0 := by
  apply faith
  intro d _
  rw [a.derivative,he]
  simp only [PointMultiplet.rightHook,HookFrame.p,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,k.stationary,smul_zero,add_zero,map_zero]

include a in
theorem FrameCharges.move_q (C : MultipletChart Z₀ F) (j : BandTest H) (v : Y) :
    band_eval C l j (R.q v) = band_eval C l (j.charge Z₀ z) v := by
  have b := polar_variation C j.nonneg z true (l v)
  have c := polar_variation C j.nonneg z false (l v)
  rw [Bool.not_true] at b
  rw [Bool.not_false] at c
  change j.probe false (C.part false j.d (l (R.q v))) +
    j.probe true (C.part true j.d (l (R.q v))) = _
  rw [a.dotted,b,c,add_comm]
  rfl

include a in
theorem FrameCharges.move_p (C : MultipletChart Z₀ F) (i : Fin 2) (j : BandTest H) (v : Y) :
    band_eval C l j (R.p i v) = band_eval C l (j.derivative J y i) v := by
  change j.probe false (C.part false j.d (l (R.p i v))) +
    j.probe true (C.part true j.d (l (R.p i v))) = _
  rw [a.derivative,polar_derivative C j.nonneg,polar_derivative C j.nonneg]
  rfl

#print axioms XuGap.EnergyUnits.FrameCharges.derivative
#print axioms XuGap.EnergyUnits.FrameCharges.constant
#print axioms XuGap.EnergyUnits.FrameCharges.move_q
#print axioms XuGap.EnergyUnits.FrameCharges.move_p
end EnergyUnits
end XuGap
