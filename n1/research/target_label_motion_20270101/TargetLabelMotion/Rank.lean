import TargetLabelMotion.Basis
import TargetLabelMotion.Choice

/-! The remaining nondegeneracy question on a specified quotient. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {o' : Ops (Field → ℂ)}
  {j : (Field → ℂ) →ₗ[ℂ] V} {π : X.R →ₗ[ℂ] V}

theorem rank_test (h : IsBare X mix ι) :
    (∀ u, π (X.b u) = 0 → X.b u = 0) ↔
    LinearIndependent ℂ (fun l : Index => π (X.b (unit l))) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro f a ha i
    have e := (direct h (expand a)).1 (f _ (by simpa [expand] using ha))
    exact congrFun (direct_expansion a e) i
  · intro b u e
    have r := (direct h _).2 (remainder u)
    rw [map_sub, sub_eq_zero] at r
    have q : reduce u = 0 := by
      rw [r] at e
      exact funext (b _ (by simpa [expand] using e))
    rw [r, q]
    simp [expand]

theorem nondegenerate (h : IsBare X mix ι) (e : ∀ u, π (X.b u) = timed j u) :
    (∀ u, timed j u = 0 → X.b u = 0) ↔
    LinearIndependent ℂ (fun l : Index => j (unit l)) := by
  rw [faithful_iff h e,Fintype.linearIndependent_iff]
  constructor
  · intro f a ha i
    have r := (f (expand a)).1 (by simpa [expand] using ha)
    exact congrFun (direct_expansion a r) i
  · intro b u
    refine ⟨fun k => ?_,kills h e u⟩
    have r := kills h e _ (remainder u)
    rw [map_sub, sub_eq_zero] at r
    have q : reduce u = 0 := by
      rw [r] at k
      exact funext (b _ (by simpa [expand] using k))
    have a := remainder u
    simpa [q,expand] using a

theorem raw_independent (h : IsBare X mix ι) :
    LinearIndependent ℂ (fun l : Index => X.b (unit l)) :=
  (rank_test (π := LinearMap.id) h).1 (fun _ e => e)

theorem raw_range (h : IsBare X mix ι) :
    LinearMap.range X.b = Submodule.span ℂ (Set.range fun l : Index => X.b (unit l)) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    have r := (direct h _).2 (remainder u)
    rw [map_sub, sub_eq_zero] at r
    rw [r, expand, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩

theorem raw_dimension (h : IsBare X mix ι) :
    Module.finrank ℂ (LinearMap.range X.b) = 26 := by
  rw [raw_range h,finrank_span_eq_card (raw_independent h)]
  exact count

end
end TargetLabelMotion

#print axioms TargetLabelMotion.rank_test
#print axioms TargetLabelMotion.nondegenerate
#print axioms TargetLabelMotion.raw_independent
#print axioms TargetLabelMotion.raw_range
#print axioms TargetLabelMotion.raw_dimension
