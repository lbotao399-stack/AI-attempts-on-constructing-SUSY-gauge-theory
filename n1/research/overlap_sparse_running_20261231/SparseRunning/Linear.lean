import SparseRunning.Blocks

/-! Cayley-Hamilton with the length recorded. Adapted from Flow.exists_monic and Flow.small_component. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow
open Polynomial
namespace SparseRunning

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem charpoly_bound [FiniteDimensional ℂ V] (A : V →L[ℂ] V) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = Module.finrank ℂ V ∧ ∀ v : V, ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k • (A ^ k) v = 0 := by
  let B : Module.End ℂ V := A
  refine ⟨B.charpoly, B.charpoly_monic, B.charpoly_natDegree, fun v => ?_⟩
  have h := LinearMap.congr_fun B.aeval_self_charpoly v
  rw [aeval_eq_sum_range, LinearMap.sum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
  have e (k : ℕ) (v : V) : (A ^ k) v = (B ^ k) v := by
    induction k generalizing v with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, Module.End.mul_apply, ih]; rfl
  rw [e, LinearMap.smul_apply]

/-- The one component in a sparse block determines a global exponential upper bound. -/
theorem component [FiniteDimensional ℂ V] (A : V →L[ℂ] V) (ℓ : V →L[ℂ] ℂ) {F : ℕ → V} (h : Small fun m => F (m + 1) - A (F m))
    (t : Blocks (Module.finrank ℂ V) (fun m => ℓ (F m))) : Small fun m => ℓ (F m) := by
  obtain ⟨p, mon, degree, zero⟩ := charpoly_bound A
  have roots : (p.roots.map fun z => X - C z).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon (splits_iff_card_roots.1 (IsAlgClosed.splits p))
  have card : p.roots.card = Module.finrank ℂ V :=
    (splits_iff_card_roots.1 (IsAlgClosed.splits p)).trans degree
  refine many_roots p.roots _ (card.symm ▸ t) ?_
  rw [roots]
  refine (Small.sum (Finset.range (p.natDegree + 1)) fun k _ => (small_pow A h k).map (p.coeff k • ℓ)).congr fun m => ?_
  have z := congrArg ℓ (zero (F m))
  rw [map_sum, map_zero] at z
  rw [aeval_S, ← sub_zero (∑ k ∈ _, p.coeff k * _), ← z, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [ContinuousLinearMap.smul_apply, map_sub, smul_sub, map_smul, smul_eq_mul]

end SparseRunning

#print axioms SparseRunning.charpoly_bound
#print axioms SparseRunning.component
