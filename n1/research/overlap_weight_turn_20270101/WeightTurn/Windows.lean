import WeightTurn.Projection
import WeightTurn.Free

/-! The schedule projections can all be chosen before the normalization scales. Their symmetry is simultaneous, and they also respect precisely the given free kernel. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

theorem window_reflection (a : Fin 4) (n : ℕ) (V : Label) :
    window n (lrefl a V) = lrefl a (window n V) := by
  simp only [window_apply,map_sum,reflection_part]

theorem window_plane (a b : Fin 4) (n : ℕ) (V : Label) :
    window n (lquarter a b V) = lquarter a b (window n V) := by
  simp only [window_apply,map_sum,rotate_part]

theorem window_phase (n : ℕ) (V : Label) :
    window n (lQuarter V) = lQuarter (window n V) := by
  simp only [window_apply,map_sum,phase_part]

theorem window_parity (n : ℕ) (V : Label) :
    window n (lpar V) = lpar (window n V) := by
  simp only [window_apply,map_sum,parity_part]

theorem window_free {V : Label} (h : V ∈ freeNull) (n : ℕ) : window n V ∈ freeNull := by
  rw [window_apply]
  exact Submodule.sum_mem _ fun _ _ => free_part h _

theorem free_iff (V : Label) : V ∈ freeNull ↔ ∀ d, part d V ∈ freeNull := by
  refine ⟨free_part, fun h => ?_⟩
  obtain ⟨n,hn⟩ := OneMap.exists_dim V
  rw [← parts hn]
  exact Submodule.sum_mem _ fun m _ => h m

theorem simultaneous :
    ∃ q : ℕ → Module.End ℂ Label,
      (∀ n V, q n V ∈ Label.dim n) ∧
      (∀ n, ∀ V ∈ Label.dim n, q n V = V) ∧
      (∀ m n V, q m (q n V) = q (min m n) V) ∧
      (∀ a n V, q n (lrefl a V) = lrefl a (q n V)) ∧
      (∀ a b n V, q n (lquarter a b V) = lquarter a b (q n V)) ∧
      (∀ n V, q n (lpar V) = lpar (q n V)) ∧
      (∀ n V, q n (lQuarter V) = lQuarter (q n V)) ∧
      (∀ n, ∀ V ∈ freeNull, q n V ∈ freeNull) ∧
      (∀ n, q (n+1) - q n = part (n+1)) :=
  ⟨window,window_dim,fun _ _ h => window_fixes h,nested,window_reflection,
    window_plane,window_parity,window_phase,fun _ _ h => window_free h _,increment⟩

end WeightTurn

#print axioms WeightTurn.window_reflection
#print axioms WeightTurn.window_plane
#print axioms WeightTurn.window_phase
#print axioms WeightTurn.window_parity
#print axioms WeightTurn.window_free
#print axioms WeightTurn.free_iff
#print axioms WeightTurn.simultaneous
