import TargetBareSeeds.Residual

/-! All four statistical requirements use the same fixed physical array. This theorem does not assume a bound on the differentiated array. -/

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
def torus (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (Z : ℕ → ℕ → Matrix Field Field ℂ) (G : Seeds) : Prop :=
  two p N c β Z G ∧ (∀ m, Nonempty (Plain p N c β G m)) ∧
    ∀ φ T, StrictMono φ → bareLimit p N c β G φ T → many p T

def tests (Y : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ) (G : Seeds) : Prop :=
  bareBound p N c β G ∧ probes p N c β Z G reference ∧
    (∀ m, Nonempty (Y.WordComparison c β m)) ∧
    ∀ φ T, StrictMono φ → bareLimit p N c β G φ T → many p T

include h k in
theorem many_bare_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : two p N c β Z (mixtures F)) :
    (∀ φ T, StrictMono φ → bareLimit p N c β (family p N F) φ T → many p T) ↔
    (∀ φ T, StrictMono φ → bareLimit p N c β (mixtures F) φ T → many p T) := by
  have b := (no_new_probes h k hc hp hN β).mpr a
  have x := TargetBareDifferences.marked_probes h hc a.2
  have y := TargetBareDifferences.marked_probes k hc b.2
  rw [plain_many k hc y,plain_many h hc x]
  exact many_iff h k hc hp hN ((price_tests h hc hp).mp a).1

include h k in
theorem auxiliary_iff (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (a : two p N c β Z (mixtures F)) :
    (∀ m, Nonempty (Y.WordComparison c β m)) ↔
    (∀ m, Nonempty (Plain p N c β (mixtures F) m)) := by
  have x := TargetBareDifferences.marked_probes h hc a.2
  have d := ((price_tests h hc hp).mp a).1
  exact forall_congr' fun m => (comparison_iff h k hc hp (hN m) d).trans (plain_iff h hc (hp m) x)

include h k in
theorem transfer (hc : IsCutoff c) (hp : ∀ i, 0 < p i)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) :
    tests Y c β (family p N F) ↔ torus p N c β Z (mixtures F) := by
  unfold tests torus
  rw [← and_assoc,← two,no_new_probes h k hc hp hN]
  exact and_congr_right fun a =>
    and_congr (auxiliary_iff h k hc hp hN a) (many_bare_iff h k hc hp hN a)

end
end TargetBareSeeds

#print axioms TargetBareSeeds.torus
#print axioms TargetBareSeeds.tests
#print axioms TargetBareSeeds.many_bare_iff
#print axioms TargetBareSeeds.auxiliary_iff
#print axioms TargetBareSeeds.transfer
