import ChargeLimit.IntrinsicFinite
import ChargeLimit.IntrinsicPatch

/-! Six simultaneous finite linear readings. Every test in every
stencil lies in the prescribed open patch of its order. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap Topology FourierTransform
namespace ChargeLimit.Intrinsic
open Physical Ordered Tubes Born
open Reconstruction (Patch Envelope envelope_iff envelope_of_spectral)
open Coordinates (Stage nested nested_iff nested_of_limits Track)
variable {k : ℕ} {D E : Data} {L K : Regulators} {B : TestFamily} {P : Patch k}
variable {z y w : ℂ} {F G : Data → ℂ}
open GNS
variable (U : Patch 2) (V : Patch 3)

lemma accessible_weight (c : Channel B) :
    (fun D => c.weight D) ∈ accessible U :=
  accessible_words U (finite_reading (norm_length c.1 (supported.compact c.inside)))

lemma accessible_energy (c : Channel B) :
    (fun D => c.energy D) ∈ accessible U :=
  accessible_words U (finite_reading (derivative_length c.1 (supported.compact c.inside)))

lemma accessible_action (c : Channel B) (z y : ℂ) :
    (fun D => c.action D z y) ∈ accessible V :=
  accessible_words V (finite_reading (action_length z y c.1 c.2.1 (supported.compact c.inside)))

def finiteSix (L : Regulators) (i : Index B) (s : Stage) : Six :=
  ⟨finite (accessible_slot U i.1 1 0) L s,
   finite (accessible_slot U i.1 0 1) L s,
   finite (accessible_weight U i.2) L s,
   finite (accessible_energy U i.2) L s,
   finite (accessible_action V i.2 1 0) L s,
   finite (accessible_action V i.2 0 1) L s⟩

theorem finite_six (hb : BoundedLimit L) (i : Index B) :
    Approximates nested (finiteSix U V L i) (sample L.table i) := by
  have he : Envelope L.table := envelope_of_spectral hb.regular hb.tests.1
  exact ⟨finite_limit (accessible_slot U i.1 1 0) hb.converges he,
    finite_limit (accessible_slot U i.1 0 1) hb.converges he,
    finite_limit (accessible_weight U i.2) hb.converges he,
    finite_limit (accessible_energy U i.2) hb.converges he,
    finite_limit (accessible_action V i.2 1 0) hb.converges he,
    finite_limit (accessible_action V i.2 0 1) hb.converges he⟩

end ChargeLimit.Intrinsic
