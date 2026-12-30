import Mathlib

/-! Only finitely many factors occur in a fixed word polynomial.
On their span it suffices to interpolate scalar point evaluations. -/
noncomputable section
open Module
namespace PhysicalSector

variable {V I J K : Type} [AddCommGroup V] [Module ℂ V]

theorem interpolate_finite [Finite I] (v : I → V)
    (L : J → V →ₗ[ℂ] ℂ) (sep : ∀ z, (∀ j, L j z = 0) → z = 0)
    (d : K → I → ℂ)
    (ev : ∀ j, (fun i => L j (v i)) ∈ Submodule.span ℂ (Set.range d)) :
    v ∈ Submodule.span ℂ (Set.range (fun p : K × V => fun i => d p.1 i • p.2)) := by
  let W := Submodule.span ℂ (Set.range v)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  let u : I → W := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let D := Submodule.span ℂ (Set.range d)
  have m (f : W →ₗ[ℂ] ℂ) : (fun i => f (u i)) ∈ D := by
    have hf : f ∈ Submodule.span ℂ (Set.range fun j => (L j).comp W.subtype) := by
      apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
      intro z hz
      have a : z = 0 := Subtype.ext (sep z fun j => (Submodule.mem_iInf _).mp hz j)
      rw [a]
      exact (LinearMap.ker f).zero_mem
    induction hf using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact ev j
    | zero => exact D.zero_mem
    | add x y _ _ hx hy => exact D.add_mem hx hy
    | smul c y _ hy => exact D.smul_mem c hy
  let T := Submodule.span ℂ (Set.range (fun p : K × V => fun i => d p.1 i • p.2))
  have mul (f : I → ℂ) (hf : f ∈ D) (w : V) :
      (fun i => f i • w) ∈ T := by
    induction hf using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,rfl⟩ := hy
      exact Submodule.subset_span (Set.mem_range_self (k,w))
    | zero => simp only [Pi.zero_apply, zero_smul]; exact T.zero_mem
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_smul]
      exact T.add_mem hx hy
    | smul c y _ hy =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
      exact T.smul_mem c hy
  let b := Module.finBasis ℂ W
  have e : v = ∑ j, fun i => b.coord j (u i) • (b j : V) := by
    funext i
    have h := congrArg W.subtype (b.sum_repr (u i))
    rw [Finset.sum_apply]
    simpa only [map_sum, map_smul, Basis.coord_apply, Submodule.subtype_apply] using h.symm
  rw [e]
  exact T.sum_mem fun j _ => mul _ (m (b.coord j)) _

theorem rows_finite [Finite I] (v : I → V)
    (L : J → V →ₗ[ℂ] ℂ) (sep : ∀ z, (∀ j, L j z = 0) → z = 0)
    (d : K → I → ℂ)
    (ev : ∀ j, (fun i => L j (v i)) ∈ Submodule.span ℂ (Set.range d)) :
    ∃ (n : ℕ) (k : Fin n → K) (w : Fin n → V), ∀ i, v i = ∑ j, d (k j) i • w j := by
  classical
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (interpolate_finite v L sep d ev)
  let a := (Fintype.equivFin (↥c.support)).symm
  refine ⟨_, fun j => (a j).val.1, fun j => c (a j).val • (a j).val.2, fun i => ?_⟩
  rw [← e, Finsupp.sum, Finset.sum_apply, ← Finset.sum_attach]
  simp only [Pi.smul_apply]
  refine (Equiv.sum_comp a (fun j => c j.val • d j.val.1 i • j.val.2)).symm.trans ?_
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

#print axioms PhysicalSector.interpolate_finite
#print axioms PhysicalSector.rows_finite
end PhysicalSector
