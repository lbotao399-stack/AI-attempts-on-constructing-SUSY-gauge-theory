import LocalBounds.CharacterMove
import LocalBounds.SpinPhysical

/-!
# From the physical motion to a joint positive-energy spectral model

Only the existing positive integer exhaustion and the four bounded
window derivatives are used in the kinematics. Positivity of the
Hamiltonian on the common core suffices for the energy sign.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum (Motion Generators Sector)

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

theorem Compose.translation_model (g : Generators m)
    (positive : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (η : Measure X) (S : Model H η),
      ∀ x, m.U x = S.U (-x) := by
  obtain ⟨X,ms,η,W,χ,hc,hm,act⟩ :=
    gelfand_diagonal (motionAlgebra m) (closed_star_closed _) (motion_comm m)
  let Z : Chart H η :=
    { W := W
      k := fun z => charFour g (χ z)
      measurable := char_measurable g χ hm
      form := character_form g W χ act positive }
  refine ⟨X,ms,η,Z.model,chart_translation (m := m) Z ?_⟩
  exact character_translation g W χ act hc

theorem Compose.charged_model {g : Generators m} {e : Continuum.Grading s}
    (q : Continuum.Charges g e) :
    ∃ (X : Type u) (_ : MeasurableSpace X) (η : Measure X) (S : Model H η),
      ∀ x, m.U x = S.U (-x) :=
  translation_model g q.positive

#print axioms XuGap.Compose.translation_model
#print axioms XuGap.Compose.charged_model
end XuGap
