-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Covariant

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson

/-- A fine gauge rotation supported away from the next embedded sites
    preserves the original transition density at each fixed output. -/
theorem fixed_output_rotation {G : Gauge} {c f : Side}
    (S : StepData c f) (h : S.patch.Branches S.kernel G)
    (t : Site f → G.El) (ht : ∀ x, t (S.ratio.embed x) = 1)
    (β : ℝ) (U : Config G f) (V : Config G c) :
    S.density β (Lattice.gauge t U) V = S.density β U V := by
  have he : Lattice.gauge (t ∘ S.ratio.embed) V = V := by
    funext e
    simp [Lattice.gauge, ht]
  simpa only [he] using S.covary h t β U V

#print axioms fixed_output_rotation
end OctoberRecovery
