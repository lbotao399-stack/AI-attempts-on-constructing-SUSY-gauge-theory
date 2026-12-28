import XuGap.LocalRotations
import XuGap.LocalChoice
import XuGap.CapLift

/-!
# The measurable spin kinematics supply the cap section used at low energy
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}

variable [MeasurableSpace Λ] [BorelSpace Λ] [IsTopologicalGroup Λ]
    [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    {A : LorentzAction J Λ} (B : SpinKinematics A)

include B in
theorem SpinKinematics.has_cap : Nonempty (CapLift A) := by
  let p := fun (z : ℝ × ℝ) (g : Λ) => A.momentum g = spatialTurn (capTurn z.1 z.2).symm
  have h : p 0 1 := by
    funext q
    rw [A.unitMomentum]
    exact Prod.ext rfl (capTurn_symm_zero q.2).symm
  obtain ⟨s,hs,hc,he⟩ := choice_continuous_at_origin h
    (fun z => A.rotation _ (capTurn_symm_det z.1 z.2)) B.cap_near_one
  exact ⟨⟨fun a b => s (a,b),hs,hc,fun a b _ => he (a,b)⟩⟩

#print axioms XuGap.SpinKinematics.has_cap

end XuGap
