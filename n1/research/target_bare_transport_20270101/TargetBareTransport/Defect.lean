import TargetBareTransport.Subsequence

/-! Reference nullity on every cutoff limit is equivalent to one full-cutoff test beside any fixed surrounding word, under the fixed-word bound. -/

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

def slotTest (X : RawArray p N Z) (ι : Bare →ₗ[ℂ] X.R) (c : SU2 → ℝ)
    (β : ℕ → ℕ → ℝ) (ref : (Field → ℂ) →ₗ[ℂ] Bare) : Prop :=
  ∀ (m : ℕ) (a : Field → ℂ) (u v : Word X.R) (f : Test),
    Separate (p m) (u ++ (X.b a - ι (ref a),f) :: v) →
    Tendsto (fun n => X.value c β m n (u ++ (X.b a - ι (ref a),f) :: v)) atTop (𝓝 0)

theorem null_of_slots (h : slotTest X ι c β ref) : NullReference X ι c β ref := by
  intro φ T hg ht m a u v f hu
  exact tendsto_nhds_unique (ht m _ hu) ((h m a u v f hu).comp hg.tendsto_atTop)

theorem slots_of_null (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (b : X.Bounded c β)
    (h : NullReference X ι c β ref) : slotTest X ι c β ref := by
  intro m a u v f hu
  apply full_test hc hp b
  intro φ T hg ht
  have lim := ht m _ hu
  rw [h φ T hg ht m a u v f hu] at lim
  exact lim

theorem slots_iff (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (b : X.Bounded c β) :
    slotTest X ι c β ref ↔ NullReference X ι c β ref :=
  ⟨null_of_slots,slots_of_null hc hp b⟩

end
end TargetBareTransport

#print axioms TargetBareTransport.slotTest
#print axioms TargetBareTransport.null_of_slots
#print axioms TargetBareTransport.slots_of_null
#print axioms TargetBareTransport.slots_iff
