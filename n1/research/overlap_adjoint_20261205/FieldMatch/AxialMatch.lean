import SpinCompact
import LocalBounds.PhysicalHook
import LocalBounds.SpinSmears
import XuGap.VectorMotion

/-!
# The axial vacuum leg from the primary compact smears
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F} [MeasurableSpace L] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {r : L}
    {Ψ : Continuum.Fields m hookTests Λ} {D : Continuum.Currents Ψ}
    {tensor : D1.Vec → D1.Vec → V}

omit [MeasurableSpace L] in
theorem axial_reading (same : q.physical = Z.fields.susy)
    (raw : PhysicalHook.Primaries (sameFields same F) D encode tensor)
    {f : Hook.S} (hf : HasCompactSupport f.val) (w : Momentum) :
    axialTest D f (coordinates w) =
      (D1.tested (sameFields same F) (encode f)
        (directionRead w (fun k => F.J k.1 k.2)) s.Ω : H) := by
  have primary (i : Fin 4) :
      PhysicalHook.test (sameFields same F) (encode f) (pauliRead i (fun k => F.J k.1 k.2)) =
        Hook.sg i • (D.J i f).act := by
    have idJ {U : Submodule ℂ H} {S S' : Superalgebra U}
        (eq : S' = S) (N : PointMultiplet S V τ) :
        D1.J (sameFields eq N) = fun k => N.J k.1 k.2 := by
      cases eq
      rfl
    have a := raw.axial f hf i
    rw [idJ] at a
    exact a
  change axialTest D f (coordinates w) =
    (PhysicalHook.test (sameFields same F) (encode f)
      (directionRead w (fun k => F.J k.1 k.2)) s.Ω : H)
  simp only [axialTest,tangent_apply,directionRead,map_sum,map_smul,primary,
    LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  simp only [Complex.coe_smul,Submodule.coe_smul_of_tower]
  rfl

include A in
theorem axial_spin (same : q.physical = Z.fields.susy) (split : splitTests C encode)
    (spin : spinMatch B T)
    (raw : PhysicalHook.Primaries (sameFields same F) D encode tensor)
    (h : SL2) (f : Hook.S) (hf : HasCompactSupport f.val) (i : Fin 4) :
    T h (axialTest D f (spinTest h (Hook.e i))) =
        axialTest D (spinTestFunction h f) (Hook.e i) := by
  obtain ⟨r,mat,act⟩ := spin h
  obtain ⟨w,hw⟩ : ∃ w, coordinates (Z.action.position r w) = Hook.e i := by
    obtain ⟨z,hz⟩ := coordinates.surjective (Hook.e i)
    obtain ⟨w,hw⟩ := (Z.action.position r).surjective z
    exact ⟨w,by rw [hw,hz]⟩
  rw [← hw,position_match mat,axial_reading q same raw hf,
    axial_reading q same raw (spin_test_compact h hf),act]
  have a := spin_tested A q same split mat hf
    (directionRead w (fun k => F.J k.1 k.2)) s.Ω
  rw [vacuum_spin q same,A.axial_vector] at a
  exact congrArg Subtype.val a

#print axioms XuGap.EnergyUnits.axial_reading
#print axioms XuGap.EnergyUnits.axial_spin
end EnergyUnits
end XuGap
