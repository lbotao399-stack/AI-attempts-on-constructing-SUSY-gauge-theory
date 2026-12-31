import ChargeLimit.AngularExchange
import ChargeLimit.ReflectedConstruction

/-! The construction implication using angular comparisons on the
ordered Euclidean numbers in place of real-edge field axioms. -/
noncomputable section
open Paper
namespace ChargeLimit.Reconstruction
open Ordered GNS Coordinates Reflection Rotation Physical Tubes
variable {P : ∀ k, Patch k} {L : Regulators}

lemma Sampled.rows (h : Sampled P L) (hi : Isotropic L.table) (ha : Angular L.table) :
    RowChecks (decoded P L) := by
  rw [h.decoded_eq]
  exact ha.rows ((sampled_iff P).mp h).2 hi

theorem Sampled.rotations (B : TestFamily) (h : Sampled P L) (hn : shrink L = L)
    (hp : AsymptoticReflection L) (hi : Isotropic L.table) (ha : Angular L.table)
    (hv : VacuumBounds (decoded P L)) (hs : Free.LatticeShort L)
    (hw : Passes B (measurements B L.table)) : Paper.SuperYangMills :=
  h.from_comparison B hn hp (h.rows hi ha) hv hs hw

end ChargeLimit.Reconstruction
