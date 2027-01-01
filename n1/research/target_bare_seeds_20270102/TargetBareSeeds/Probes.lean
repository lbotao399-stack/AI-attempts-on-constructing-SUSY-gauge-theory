import TargetBareSeeds.Marked

/-! The original 26 marked tests at a fixed period. No fitted differentiation, no limiting family and no estimate on differentiated spectators is an input here. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
variable {q q' : Packet X.R Y.R}
def two (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (G : Seeds) : Prop :=
  bareBound p N c β G ∧ probes p N c β Z G reference

theorem price_tests {G : Seeds} (x : IsBare X G ι)
    (hc : IsCutoff c) (hp : ∀ i, 0 < p i) :
    two p N c β Z G ↔ X.Bounded c β ∧ NullReference X ι c β reference := by
  rw [joint_iff x hc hp,two]
  exact and_congr Iff.rfl ⟨TargetBareDifferences.marked_probes x hc,
    fun a => (probes_iff x hc).mpr (normalize x a)⟩

include h k in
theorem no_new_probes (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (β : ℕ → ℕ → ℝ) :
    two p N c β Z (family p N F) ↔ two p N c β Z (mixtures F) :=
  (price_tests k hc hp).trans ((joint h k hc hp hN β).trans (price_tests h hc hp).symm)

open TargetBareClover (Wave waves)

theorem raw_tests (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Wave) (F : Seeds) :
    two p N c β (waves Z) (family p N F) ↔ two p N c β (waves Z) (mixtures F) := by
  obtain ⟨X,ι,H⟩ := TargetBareClover.raw p N Z F
  obtain ⟨Y,κ,K⟩ := TargetBareDifferences.family_raw p N Z F
  exact no_new_probes H K hc hp hN β

end
end TargetBareSeeds

#print axioms TargetBareSeeds.two
#print axioms TargetBareSeeds.price_tests
#print axioms TargetBareSeeds.no_new_probes
#print axioms TargetBareSeeds.raw_tests
