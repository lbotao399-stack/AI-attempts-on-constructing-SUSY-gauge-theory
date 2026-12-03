import Std

/-!
Finite-dimensional variational part of the Wilson pin obstruction.
The scalar field stays implicit. Subspaces are represented by their carriers
and dimensions. The sole linear-algebra law used is the dimension formula
for a sum and intersection. A count uses the maximal dimension of a subspace
on which all nonzero vectors satisfy the selected strict inequality.
-/

namespace D10.PinInertia

structure DimensionData (E S : Type) where
  zero : E
  mem : E → S → Prop
  dim : S → Nat
  ambient : Nat
  meet : S → S → S
  join : S → S → S
  mem_meet : ∀ v A B, mem v (meet A B) ↔ mem v A ∧ mem v B
  dim_modular : ∀ A B, dim (meet A B) + dim (join A B) = dim A + dim B
  dim_le : ∀ A, dim A ≤ ambient

variable {E S : Type} (G : DimensionData E S)

/-- Finite-dimensional Hermitian spectral counts have exactly this
variational description for the strict sublevel of a Rayleigh quotient. -/
def Good (below : E → Prop) (A : S) : Prop :=
  ∀ v, G.mem v A → v ≠ G.zero → below v

def IsIndex (below : E → Prop) (n : Nat) : Prop :=
  (∃ A, Good G below A ∧ G.dim A = n) ∧
  (∀ A, Good G below A → G.dim A ≤ n)

/-- Restrict a maximizing subspace to a comparison subspace of codimension
at most r. Within it the old strict sign implies the new strict sign. -/
theorem variational_loss {p q : E → Prop} {a b r : Nat} {K : S}
    (ha : IsIndex G p a) (hb : IsIndex G q b)
    (hcodim : G.ambient ≤ G.dim K + r)
    (hcompare : ∀ v, G.mem v K → p v → q v) : a ≤ b + r := by
  obtain ⟨A, hA, heq⟩ := ha.1
  have hmeet : Good G q (G.meet A K) := by
    intro v hv hnonzero
    have h := (G.mem_meet v A K).mp hv
    exact hcompare v h.2 (hA v h.1 hnonzero)
  have hm := hb.2 (G.meet A K) hmeet
  have hd := G.dim_modular A K
  have hu := G.dim_le (G.join A K)
  omega

/-- The signed inertia budgets can differ: only the nonpositive subspace
of the first perturbation, or the nonnegative one of the second, is used
in the corresponding direction. -/
theorem counts_separate {p₀ q₀ p₁ q₁ : E → Prop} {n₀ n₁ m₀ m₁ r₀ r₁ : Nat}
    {K₀ K₁ : S}
    (hp₀ : IsIndex G p₀ n₀) (hq₀ : IsIndex G q₀ m₀)
    (hp₁ : IsIndex G p₁ n₁) (hq₁ : IsIndex G q₁ m₁)
    (hc₀ : G.ambient ≤ G.dim K₀ + r₀)
    (hc₁ : G.ambient ≤ G.dim K₁ + r₁)
    (h₀ : ∀ v, G.mem v K₀ → q₀ v → p₀ v)
    (h₁ : ∀ v, G.mem v K₁ → p₁ v → q₁ v)
    (hsplit : n₀ + r₀ + r₁ < n₁) : m₀ < m₁ := by
  have hf := variational_loss G hq₀ hp₀ hc₀ h₀
  have hs := variational_loss G hp₁ hq₁ hc₁ h₁
  omega

/-- One-based sorted eigenvalue rank between the two threshold counts. -/
theorem common_crossing_label {countsAtLeft countsAtRight : Nat}
    (h : countsAtLeft < countsAtRight) :
    ∃ j, countsAtLeft < j ∧ j ≤ countsAtRight := by
  exact ⟨countsAtLeft + 1, by omega, by omega⟩

/-- With h=6 M^4, k=h+1 separates the flat and positive flux endpoints.
This uses the separate positive and negative ranks of the chiral pin. -/
theorem signed_pin_budget (baseline h : Nat) :
    baseline + h + h < baseline + 2 * (h+1) := by omega

#print axioms variational_loss
#print axioms counts_separate
#print axioms common_crossing_label
#print axioms signed_pin_budget

end D10.PinInertia
