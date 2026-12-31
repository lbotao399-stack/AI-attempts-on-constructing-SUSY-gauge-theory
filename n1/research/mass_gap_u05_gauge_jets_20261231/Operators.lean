import TotalJets.Result

/-! # Filtered variations and the lower and derivative subspaces -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeDag.OneMap DerivativeFields
variable {U : Current} {I : Finset (Fin 4)}

/-! The filtered operators required for the four-direction argument. -/

/-- The action of a linear shear on label indices.  The last two
conditions concern a count of spacetime indices on the same labels. -/
structure Operators where
  X : Fin 4 → Fin 4 → Module.End ℂ Label
  H : Fin 4 → Module.End ℂ Label
  X_level : ∀ i j n, ∀ V ∈ Label.dim n, X i j V ∈ Label.dim n
  H_level : ∀ i n, ∀ V ∈ Label.dim n, H i V ∈ Label.dim (n - 2)
  X_D : ∀ i j k V, X i j (D k V) =
    D k (X i j V) + if k = i then D j V else 0
  H_D : ∀ i k V, H i (D k V) =
    D k (H i V) + if k = i then X i i V else 0
  H_N : ∀ i V, H i (X i i V) = X i i (H i V) + H i V
  N_N : ∀ i j V, X i i (X j j V) = X j j (X i i V)
  N_up : ∀ i j, i ≠ j → ∀ V, X i i (X j i V) = X j i (X i i V) + X j i V
  N_down : ∀ i j, i ≠ j → ∀ V, X i j (X i i V) = X i i (X i j V) + X i j V
  switch : ∀ i j, i ≠ j → ∀ V,
    X i j (X j i V) - X j i (X i j V) = X j j V - X i i V
  positive : ∀ i (c : ℝ), 0 < c → ∀ V, X i i V + (c:ℂ) • V = 0 → V = 0
  weight : ∀ n, ∀ V ∈ Label.dim n,
    (∑ i, X i i V) + (3/2:ℂ) • charge V - ((n:ℂ)/2) • V ∈ Label.dim (n-1)

/-- The span of lower degrees and derivatives in the indicated directions. -/
def allowed (I : Finset (Fin 4)) (n : ℕ) : Submodule ℂ Label :=
  Submodule.span ℂ {V | V ∈ Label.dim (n-1) ∨
    ∃ k ∈ I, ∃ W ∈ Label.dim (n-2), V = D k W}

theorem old_mem (I : Finset (Fin 4)) (h : V ∈ Label.dim (n-1)) : V ∈ allowed I n :=
  Submodule.subset_span (Or.inl h)

theorem dir_mem (h : k ∈ I) (v : V ∈ Label.dim (n-2)) : D k V ∈ allowed I n :=
  Submodule.subset_span (Or.inr ⟨k,h,V,v,rfl⟩)

section
variable (A : Operators)

/-! How the auxiliary spans change when an index is inserted or removed. -/

theorem allowed_le (I : Finset (Fin 4)) (n : ℕ) : allowed I n ≤ Label.dim n := by
  apply Submodule.span_le.mpr
  rintro V (h | ⟨k,_,W,v,rfl⟩)
  · exact OneMap.dim_mono (Nat.sub_le n 1) h
  by_cases hn : 2 ≤ n
  · simpa only [Nat.sub_add_cancel hn] using D_level k _ W v
  rw [low_zero v (by omega),map_zero]
  exact zero_mem _

theorem allowed_finite (I : Finset (Fin 4)) (n : ℕ) : FiniteDimensional ℂ (allowed I n) :=
  Module.Finite.of_injective (Submodule.inclusion (allowed_le I n)) (Submodule.inclusion_injective _)

theorem D_allowed (i : Fin 4) (h : V ∈ allowed I n) : D i V ∈ allowed I (n+2) := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    rcases hw with h | ⟨k,hk,V,v,rfl⟩
    · by_cases hn : 1 ≤ n
      · exact old_mem _ (OneMap.dim_mono (by omega : n-1+2 ≤ n+2-1) (D_level i _ _ h))
      rw [low_zero h (by omega),map_zero]
      exact zero_mem _
    rw [D_comm]
    by_cases hn : 2 ≤ n
    · exact dir_mem hk (OneMap.dim_mono (by omega : n-2+2 ≤ n+2-2) (D_level i _ _ v))
    rw [low_zero v (by omega),map_zero,map_zero]
    exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
  | smul c _ _ x => rw [map_smul]; exact Submodule.smul_mem _ c x

/-! Shears from directions outside the span, and inversion of the shifted count. -/

theorem Operators.X_allowed (hi : i ∉ I) (j : Fin 4) (h : V ∈ allowed I n) :
    A.X i j V ∈ allowed I n := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    rcases hw with h | ⟨k,hk,V,v,rfl⟩
    · exact old_mem _ (A.X_level i j _ _ h)
    have e : k ≠ i := by rintro rfl; exact hi hk
    rw [A.X_D,if_neg e,add_zero]
    exact dir_mem hk (A.X_level i j _ _ v)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
  | smul c _ _ x => rw [map_smul]; exact Submodule.smul_mem _ c x

theorem Operators.H_allowed (hi : i ∉ I) (h : V ∈ allowed I n) :
    A.H i V ∈ allowed I (n-2) := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    rcases hw with h | ⟨k,hk,V,v,rfl⟩
    · exact old_mem _ (OneMap.dim_mono (by omega : n-1-2 ≤ n-2-1) (A.H_level i _ _ h))
    have e : k ≠ i := by rintro rfl; exact hi hk
    rw [A.H_D,if_neg e,add_zero]
    exact dir_mem hk (A.H_level i _ _ v)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact add_mem x y
  | smul c _ _ x => rw [map_smul]; exact Submodule.smul_mem _ c x

theorem back {G : Module.End ℂ Label} (h : ∀ V, G V = 0 → V = 0)
    (stable : ∀ V ∈ allowed I n, G V ∈ allowed I n) (v : G V ∈ allowed I n) :
    V ∈ allowed I n := by
  letI := allowed_finite I n
  let g : Module.End ℂ (allowed I n) := G.restrict stable
  have hin : Injective G := by
    intro X Y e
    exact sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
  have hgin : Injective g := fun _ _ e => Subtype.ext (hin (congrArg Subtype.val e))
  obtain ⟨W,hW⟩ := LinearMap.surjective_of_injective hgin ⟨G V,v⟩
  have e : W.val = V := hin (congrArg Subtype.val hW)
  exact e ▸ W.property

theorem Operators.cancel (hi : i ∉ I) {c : ℝ} (hc : 0 < c)
    (h : A.X i i V + (c:ℂ) • V ∈ allowed I n) : V ∈ allowed I n :=
  back (G := A.X i i + (c:ℂ) • LinearMap.id) (A.positive i c hc)
    (fun _ hx => add_mem (A.X_allowed hi i hx) (Submodule.smul_mem _ _ hx)) h

end

#print axioms TensorJets.Operators
#print axioms TensorJets.allowed
#print axioms TensorJets.old_mem
#print axioms TensorJets.dir_mem
#print axioms TensorJets.allowed_le
#print axioms TensorJets.allowed_finite
#print axioms TensorJets.D_allowed
#print axioms TensorJets.Operators.X_allowed
#print axioms TensorJets.Operators.H_allowed
#print axioms TensorJets.back
#print axioms TensorJets.Operators.cancel

end TensorJets
end
