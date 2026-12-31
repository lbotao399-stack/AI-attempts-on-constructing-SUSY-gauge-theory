import FrameRotations.Average

/-! A finite quadrature formula for a prescribed polynomial family, using actual unitary rotations. The weights may be complex. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

abbrev K := {g : G // g.1.1 ∈ unitary M2 ∧ g.2.1 ∈ unitary M2}

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (f : G → V)

theorem compact_span (h : ∀ l : V →ₗ[ℂ] ℂ, Pol fun g => l (f g)) (g : G) :
    f g ∈ Submodule.span ℂ (Set.range fun k : K => f k.1) := by
  let S := Submodule.span ℂ (Set.range fun k : K => f k.1)
  change f g ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).mp
  apply ext_dual
  intro l
  rw [map_zero]
  refine UnitaryMean.dense WardProof.UnitaryDense (h (l ∘ₗ S.mkQ)) (Pol.const 0) ?_ g
  intro k a b
  have u : f k ∈ S := Submodule.subset_span ⟨⟨k,a,b⟩,rfl⟩
  change l (Submodule.Quotient.mk (p := S) (f k)) = 0
  rw [(Submodule.Quotient.mk_eq_zero S).mpr u,map_zero]

theorem augment (h : ∀ l : V →ₗ[ℂ] ℂ, Pol fun g => l (f g)) (L : V × ℂ →ₗ[ℂ] ℂ) :
    Pol fun g => L (f g,1) := by
  have r (g : G) : L (f g,1) = (L ∘ₗ LinearMap.inl ℂ V ℂ) (f g) + L (0,1) := by
    rw [LinearMap.comp_apply,LinearMap.inl_apply,← map_add]
    simp
  simp only [r]
  exact (h _).add (Pol.const _)

theorem quadrature [FiniteDimensional ℂ V]
    (h : ∀ l : V →ₗ[ℂ] ℂ, Pol fun g => l (f g)) :
    ∃ (s : Finset K) (w : K → ℂ), (∑ k ∈ s, w k) = 1 ∧
      ∀ l : V →ₗ[ℂ] ℂ, (∑ k ∈ s, w k * l (f k.1)) = m (fun g => l (f g)) := by
  let F : G → V × ℂ := fun g => (f g,1)
  have a : ∀ l : V × ℂ →ₗ[ℂ] ℂ, Pol fun g => l (F g) := augment f h
  obtain ⟨v,hv,e⟩ := mean_vec _ F (compact_span F a) a
  obtain ⟨w,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  refine ⟨w.support,w,?_,fun l => ?_⟩
  · simpa only [Finsupp.sum,map_sum,map_smul,LinearMap.snd_apply,F,smul_eq_mul,mul_one,
      m_const] using e (LinearMap.snd ℂ V ℂ)
  · simpa only [Finsupp.sum,map_sum,map_smul,LinearMap.fst_apply,F,smul_eq_mul,LinearMap.comp_apply]
      using e (l ∘ₗ LinearMap.fst ℂ V ℂ)

end FrameRotations

#print axioms FrameRotations.compact_span
#print axioms FrameRotations.augment
#print axioms FrameRotations.quadrature
