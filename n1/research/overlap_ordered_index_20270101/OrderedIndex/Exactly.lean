import OrderedIndex.Requested

/-! At every dimension the glued fields generate precisely the lower layers modulo the original subspace. A requested phase is realized inside that dimension. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.Symmetry LatticeCharacter
open LatticeDag.OneMap
namespace OrderedIndex

variable {tr : Trajectory}

structure Universal (n₀ : ℕ) (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam)
    (S : Renormalization tr) : Prop where
  equivariant : Covariant S
  aligned : Aligned S
  initial : ∀ V ∈ Label.dim n₀, fam S V - fam (R n₀) V ∈ Z
  represent : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n,
    ∃ W ∈ Label.dim n, fam (R n) V - fam S W ∈ Z
  pure : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∀ z, Root z → lQuarter V = z • V →
    ∃ W ∈ Label.dim n, lQuarter W = z • W ∧ fam (R n) V - fam S W ∈ Z
  exact_range : ∀ n, n₀ ≤ n → ∀ W : Submodule ℂ Fam, Z ≤ W →
    (ContainsThrough R n₀ n W ↔ ∀ V ∈ Label.dim n, fam S V ∈ W)

theorem consistent (n₀ : ℕ) (R : ℕ → Renormalization tr) (Z : Submodule ℂ Fam) (Zrefl : ∀ μ, ∀ F ∈ Z, frefl μ F ∈ Z)
    (stable : ∀ F ∈ Z, familyQuarter F ∈ Z)
    (refl : ∀ n, n₀ ≤ n → ∀ μ, ∀ V ∈ Label.dim n, fam (R n) (lrefl μ V) - frefl μ (fam (R n) V) ∈ Z)
    (quarter : ∀ n, n₀ ≤ n → commutesMod (R n) n Z)
    (older : ∀ n, n₀ ≤ n → ∀ V ∈ Label.dim n, ∃ W ∈ Label.dim n, fam (R (n + 1)) V - fam (R n) W ∈ Z) :
    ∃ S, Universal n₀ R Z S := by
  obtain ⟨S,h,a,t,b,f⟩ := glue_maps n₀ R Z Zrefl stable refl quarter older
  refine ⟨S,h,a,t,b,?_,?_⟩
  · intro n hn V v z r e
    obtain ⟨W,w,s⟩ := b n hn V v
    have x := quarter n hn V v
    rw [e,map_smul] at x
    exact lift_requested a stable r (by rw [← neg_sub]; exact Z.neg_mem x) w s
  · intro n hn W hw
    refine ⟨f n hn W hw,?_⟩
    intro t j hj le V v
    obtain ⟨U,u,e⟩ := b j hj V v
    rw [← sub_add_cancel (fam (R j) V) (fam S U)]
    exact W.add_mem (hw e) (t U (dim_mono le u))

end OrderedIndex

#print axioms OrderedIndex.consistent
