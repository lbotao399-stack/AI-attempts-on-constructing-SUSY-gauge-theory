import TargetBareTransport.Many
import TargetBareTransport.Energy
import TargetBareTransport.Mirror
import TargetBareTransport.Realize

/-! Construct the original OneArray, rather than a second root type. The single presentation is chosen before any of the limits. -/

namespace TargetBareTransport
open TargetReconstruction Paper
open Filter
open scoped Topology
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
variable {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}
  {φ ψ : ℕ → ℕ} {S : ℕ → Word Y.R → ℂ} {W : Word Y.R → ℂ}

theorem assemble (h : IsBare X mix ι) (hc : IsCutoff c) {e : ℕ → ℝ}
    (blocks : ∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0)
    (alternating : ∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k)
    (turns : ∀ m n A B, RightAngle A B → CommutesAt A B (mix m n))
    (eqv : Equivariant ref) (pr : ProductBounds c p N β Z)
    (b : bareBound p N c β mix) (s : marked p N c β Z mix ref)
    (comp : ∀ m, Nonempty (X.WordComparison c β m))
    (volume : ∀ φ T, StrictMono φ → bareLimit p N c β mix φ T → many p T)
    (E : energy X c β e) :
    ∃ a : OneArray c p N β e, a.Products ∧ a.Z = Z ∧ a.mix = mix ∧ a.ref = ref := by
  let a : OneArray c p N β e :=
    { Z := Z
      mix := mix
      ref := ref
      blocks := blocks
      antisymmetric := alternating
      turns := turns
      equivariant := eqv
      null := fun _ _ k => null_of_slots ((marked_iff k).mp s)
      comparison := fun _ _ k m => (comp m).map (comparison h k)
      many := fun _ _ k => (bare_many_iff k hc s).mpr volume
      energy := fun _ _ k => move_energy h k E }
  exact ⟨a,⟨fun _ _ k => bounded_of_marked k hc b s,pr⟩,rfl,rfl,rfl⟩

end
end TargetBareTransport

#print axioms TargetBareTransport.assemble
