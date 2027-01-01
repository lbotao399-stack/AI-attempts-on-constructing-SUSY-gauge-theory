import TargetBareTransport.Assemble
import TargetBareTransport.ProbeLimit

/-! An exact test for the original dependent array with its three choices fixed. The presentation may be chosen arbitrarily once. -/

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

theorem fixed (h : IsBare X mix ι) (hc : IsCutoff c) (hp : ∀ m, 0 < p m) {e : ℕ → ℝ} :
    (∃ a : OneArray c p N β e, a.Products ∧ a.Z = Z ∧ a.mix = mix ∧ a.ref = ref) ↔
    (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) ∧
    (∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k) ∧
    (∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)) ∧
    Equivariant ref ∧ ProductBounds c p N β Z ∧ bareBound p N c β mix ∧
    marked p N c β Z mix ref ∧ (∀ m, Nonempty (X.WordComparison c β m)) ∧
    (∀ φ T, StrictMono φ → bareLimit p N c β mix φ T → many p T) ∧ energy X c β e := by
  constructor
  · rintro ⟨a,d,rfl,rfl,rfl⟩
    obtain ⟨b,s⟩ := (joint_iff h hc hp).mp ⟨d.1 X ι h,a.null X ι h⟩
    exact ⟨a.blocks,a.antisymmetric,a.turns,a.equivariant,d.2,b,s,a.comparison X ι h,
      (bare_many_iff h hc s).mp (a.many X ι h),a.energy X ι h⟩
  · rintro ⟨b,a,t,r,q,bare,s,w,v,en⟩
    exact assemble h hc b a t r q bare s w v en

theorem choose_reference (h : IsBare X mix ι) (hc : IsCutoff c) (hp : ∀ m, 0 < p m)
    {e : ℕ → ℝ} :
    (∃ a : OneArray c p N β e, a.Products ∧ a.Z = Z ∧ a.mix = mix) ↔
    (∀ m n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z m n l l' = 0) ∧
    (∀ m n ρ σ α k, Z m n (.strength ρ σ α) k = -Z m n (.strength σ ρ α) k) ∧
    (∀ m n A B, RightAngle A B → CommutesAt A B (mix m n)) ∧
    (∃ ref, Equivariant ref ∧ probes p N c β Z mix ref) ∧
    ProductBounds c p N β Z ∧ bareBound p N c β mix ∧
    (∀ m, Nonempty (X.WordComparison c β m)) ∧
    (∀ φ T, StrictMono φ → bareLimit p N c β mix φ T → many p T) ∧ energy X c β e := by
  constructor
  · rintro ⟨a,d,rfl,rfl⟩
    obtain ⟨b,q,t,eqv,pr,w,s,r,v,en⟩ :=
      (fixed h hc hp (ref := a.ref) (e := e)).mp ⟨a,d,rfl,rfl,rfl⟩
    exact ⟨b,q,t,⟨a.ref,eqv,(probes_iff h hc).mpr (normalize h s)⟩,pr,w,r,v,en⟩
  · rintro ⟨b,a,t,⟨u,r,s⟩,q,w,d,v,en⟩
    obtain ⟨A,pr,z,l,_⟩ := assemble h hc b a t (projected r) q w ((probes_iff h hc).mp s) d v en
    exact ⟨A,pr,z,l⟩

end
end TargetBareTransport

#print axioms TargetBareTransport.fixed
#print axioms TargetBareTransport.choose_reference
