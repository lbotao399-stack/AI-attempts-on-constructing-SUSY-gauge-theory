import TargetBareDifferences.Readings
import TargetBareDifferences.Family

/-! The same further energy subsequence and sign implication. No use of a zero density at the finite stages. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology Complex
open TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
open TargetBareTransport
open TargetBareClover (Wave waves reference)
variable {e : ℕ → ℝ} {F : Seeds}
def read_energy (X : RawArray p N Z) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ φ ψ S W, StrictMono φ → StrictMono ψ → X.CutoffLimit c β φ S → PeriodLimit ψ S W →
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
      (ℓ ≤ 0 → Nonempty (Readings X W))

theorem same_energy
    (h : IsBare X mix ι) (null : NullReference X ι c β ref)
    (B : BareCentralDiff p N mix)
    (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    (hN : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop)
    (hp' : Tendsto p atTop atTop)
    (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (laws : ∀ φ S, StrictMono φ → X.CutoffLimit c β φ S → X.Laws S) :
    TargetBareTransport.energy X c β e ↔ read_energy X c β e := by
  constructor
  · intro H φ ψ S W hφ hψ hS hW
    obtain ⟨ℓ,t,ht,en,r⟩ := H φ ψ S W hφ hψ hS hW
    exact ⟨ℓ,t,ht,en,fun le =>
      (same_limit h null B hc hp hN hp' cells hφ hψ hS hW (laws φ S hφ hS)).mp (r le)⟩
  · intro H φ ψ S W hφ hψ hS hW
    obtain ⟨ℓ,t,ht,en,r⟩ := H φ ψ S W hφ hψ hS hW
    exact ⟨ℓ,t,ht,en,fun le =>
      (same_limit h null B hc hp hN hp' cells hφ hψ hS hW (laws φ S hφ hS)).mpr (r le)⟩

theorem marked_probes (h : IsBare X mix ι) (hc : IsCutoff c)
    (pr : probes p N c β Z mix reference) : marked p N c β Z mix reference := by
  have a := (probes_iff h hc).mp pr
  have b := TargetBareClover.calibrate_erase LinearMap.id
  rw [TargetBareClover.calibrate_id] at b
  exact b ▸ a

def measured (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Z : ℕ → ℕ → Wave) (F : Seeds)
    (X : RawArray p N (waves Z)) : Prop :=
  ProductBounds c p N β (waves Z) ∧ bareBound p N c β (family p N F) ∧
  probes p N c β (waves Z) (family p N F) reference ∧
  (∀ m, Nonempty (X.WordComparison c β m)) ∧
  (∀ φ T, StrictMono φ → bareLimit p N c β (family p N F) φ T → many p T) ∧
  read_energy X c β e

end
end TargetBareDifferences

#print axioms TargetBareDifferences.read_energy
#print axioms TargetBareDifferences.same_energy
#print axioms TargetBareDifferences.marked_probes
#print axioms TargetBareDifferences.measured
