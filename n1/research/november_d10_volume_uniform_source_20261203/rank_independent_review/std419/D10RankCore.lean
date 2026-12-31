import Std

/-!
Lean 4.19 core audit of the rank / inertia argument. `DimensionData` and
`RankData` name exactly the supplied finite-dimensional linear algebra. The
index, the kernel restriction bound, and the two endpoint estimates are proved.
The mathlib counterpart specializes the argument to actual complex submodules.
-/

namespace D10ReviewCore

universe u v

/-- Finite-dimensional subspace incidence and the Grassmann dimension bound.
`grassmann` is dim U + dim W ≤ dim V + dim (U ∩ W), a consequence of the
dimension formula and of dim (U + W) ≤ dim V. -/
structure DimensionData (V : Type u) (S : Type v) where
  zero : V
  bottom : S
  mem : V → S → Prop
  inter : S → S → S
  dim : S → Nat
  ambient : Nat
  mem_bottom : ∀ x, mem x bottom → x = zero
  dim_bottom : dim bottom = 0
  mem_inter : ∀ x U W, mem x (inter U W) ↔ mem x U ∧ mem x W
  dim_le : ∀ W, dim W ≤ ambient
  grassmann : ∀ U W, dim U + dim W ≤ ambient + dim (inter U W)

/-- A negative-index test examines vectors different from zero. -/
def NegativeOn {V : Type u} {S : Type v} (D : DimensionData V S) (negative : V → Prop) (W : S) :=
  ∀ x, D.mem x W → x ≠ D.zero → negative x

private def greatest (P : Nat → Prop) [DecidablePred P] : Nat → Nat
  | 0 => 0
  | n + 1 => if P (n+1) then n+1 else greatest P n

private theorem greatest_spec (P : Nat → Prop) [DecidablePred P] (hzero : P 0) :
    ∀ n, P (greatest P n) := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih =>
    by_cases h : P (n+1)
    · simp [greatest, h]
    · simpa [greatest, h] using ih

private theorem le_greatest (P : Nat → Prop) [DecidablePred P] {m n : Nat}
    (hmn : m ≤ n) (hm : P m) : m ≤ greatest P n := by
  induction n with
  | zero => exact hmn
  | succ n ih =>
    by_cases h : P (n+1)
    · simpa [greatest, h] using hmn
    · have hmne : m ≠ n+1 := fun e => h (e ▸ hm)
      simpa [greatest, h] using ih (by omega)

variable {V : Type u} {S : Type v} (D : DimensionData V S)

/-- A test dimension occurs if a strictly negative subspace has that size. -/
private def Occurs (negative : V → Prop) (d : Nat) :=
  ∃ W : S, NegativeOn D negative W ∧ D.dim W = d

noncomputable def negativeIndex (negative : V → Prop) : Nat := by
  classical
  exact greatest (Occurs D negative) D.ambient

theorem exists_negativeIndex_subspace (negative : V → Prop) :
    ∃ W : S, NegativeOn D negative W ∧ D.dim W = negativeIndex D negative := by
  classical
  apply greatest_spec (Occurs D negative) _ D.ambient
  exact ⟨D.bottom, fun x hx hn => False.elim (hn (D.mem_bottom x hx)), D.dim_bottom⟩

theorem dim_le_negativeIndex {negative : V → Prop} {W : S} (hW : NegativeOn D negative W) :
    D.dim W ≤ negativeIndex D negative := by
  classical
  exact le_greatest (Occurs D negative) (D.dim_le W) ⟨W, hW, rfl⟩

/-- `kernel` and `rank` of a linear endomorphism, with its rank-nullity identity. -/
structure RankData where
  kernel : S
  rank : Nat
  rank_nullity : rank + D.dim kernel = D.ambient

/-- Intersection with the kernel loses at most the rank. -/
theorem dim_le_inter_kernel_add_rank (P : RankData D) (W : S) :
    D.dim W ≤ D.dim (D.inter W P.kernel) + P.rank := by
  have h₁ := D.grassmann W P.kernel
  have h₂ := P.rank_nullity
  omega

/-- If two forms agree on the kernel, their variational indices differ by at
most the rank. This proof works with equality of negative signs on the kernel. -/
theorem negativeIndex_bounds_of_kernel (P : RankData D) (f g : V → Prop)
    (hagrees : ∀ x, D.mem x P.kernel → (f x ↔ g x)) :
    negativeIndex D f ≤ negativeIndex D g + P.rank ∧
    negativeIndex D g ≤ negativeIndex D f + P.rank := by
  suffices one : ∀ u v : V → Prop, (∀ x, D.mem x P.kernel → (u x → v x)) →
      negativeIndex D u ≤ negativeIndex D v + P.rank from
    ⟨one f g (fun x hx => (hagrees x hx).mp), one g f (fun x hx => (hagrees x hx).mpr)⟩
  intro u v huv
  obtain ⟨W, hW, hdim⟩ := exists_negativeIndex_subspace D u
  have hrestricted : NegativeOn D v (D.inter W P.kernel) := by
    intro x hx hne
    obtain ⟨hxW, hxK⟩ := (D.mem_inter x W P.kernel).mp hx
    exact huv x hxK (hW x hxW hne)
  have h₁ := dim_le_negativeIndex D hrestricted
  have h₂ := dim_le_inter_kernel_add_rank D P W
  omega

/-- Independent endpoint pins of rank ≤ q cannot close an index difference
strictly exceeding 2q. This remains valid when either endpoint is singular. -/
theorem pinned_endpoint_separation (P₀ P₁ : RankData D)
    (bare₀ pinned₀ bare₁ pinned₁ : V → Prop) (q : Nat)
    (h₀ : ∀ x, D.mem x P₀.kernel → (bare₀ x ↔ pinned₀ x))
    (h₁ : ∀ x, D.mem x P₁.kernel → (bare₁ x ↔ pinned₁ x))
    (hr₀ : P₀.rank ≤ q) (hr₁ : P₁.rank ≤ q)
    (hgap : negativeIndex D bare₀ + 2*q < negativeIndex D bare₁) :
    negativeIndex D pinned₀ < negativeIndex D pinned₁ := by
  have ha := (negativeIndex_bounds_of_kernel D P₀ bare₀ pinned₀ h₀).2
  have hb := (negativeIndex_bounds_of_kernel D P₁ bare₁ pinned₁ h₁).1
  omega

#print axioms exists_negativeIndex_subspace
#print axioms dim_le_negativeIndex
#print axioms dim_le_inter_kernel_add_rank
#print axioms negativeIndex_bounds_of_kernel
#print axioms pinned_endpoint_separation

end D10ReviewCore
