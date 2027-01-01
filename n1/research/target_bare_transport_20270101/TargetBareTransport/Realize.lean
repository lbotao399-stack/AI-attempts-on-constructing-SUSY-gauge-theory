import TargetBareTransport.Symmetry
import TargetReconstruction.Bare.Labels
import TargetReconstruction.Bare.Reading
import TargetReconstruction.Bare.Array

/-! Instantiate the upstream bare-array theorem before any of the analytical inputs. Only the indicated leaf modules are imported. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}

theorem presentation
    (blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0)
    (alternating : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k)
    (turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)) :
    ∃ (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R), IsBare X mix ι :=
  bareArray_of angleMatrix angleEntries angleGroup
    (bareTurnMap_of angleMatrix angleEntries angleGroup)
    (bareAdjointMap_of angleMatrix angleEntries angleGroup)
    bareCountable labelGroup symmetricStable bareReading targetReading p N Z mix blocks alternating
    fun m n => turns m n _ _ BareArray.minus_angle

end
end TargetBareTransport

#print axioms TargetBareTransport.presentation
