import ToVGraph
import ToVSpace
import ToVBound

/-! The energy bound gives stability under each compact smear on smooth vectors
already in the real-time subspace. No assumption of totality is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory SectorValue
namespace EuclideanTotal
variable {T : Theory}

theorem near (r : LocalCore.Translations T) (v : T.U.smooth) (hv : (v : T.H) ∈ space T)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ w ∈ T.localVectors,
    ‖(T.U.energy k (v-w) : T.H)‖ < ε := by
  obtain ⟨w,hw,a⟩ := relative T.U T.localVectors (LocalCore.stable r)
    (fun _ : Unit => T.U.energy k) (fun _ => LocalCore.energy_mem _ _) v hv ε hε
  exact ⟨w,hw,a ()⟩

theorem reduce_bound (b : EnergyBound T) : ZeroEstimate T := by
  intro V
  obtain ⟨N,a⟩ := b V
  obtain ⟨C,s,e⟩ := a 0
  refine ⟨N,C,s,fun f v => ?_⟩
  have h := e f v
  rw [PoincareRep.energy,pow_zero,Module.End.one_apply,Nat.zero_add] at h
  exact h

theorem field_mem (r : LocalCore.Translations T) (b : ZeroEstimate T)
    (V : T.L) (f : Test) (hf : HasCompactSupport f) {v : T.U.smooth}
    (hv : (v : T.H) ∈ space T) : (T.field V f v : T.H) ∈ space T := by
  obtain ⟨N,C,s,e⟩ := b V
  let D := |C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f| + 1
  have d : 0 < D := by unfold D; positivity
  have c : C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f ≤ D :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨w,hw,h⟩ := near r v hv N (ε / D) (div_pos he d)
  refine ⟨(T.field V f w : T.H),⟨_,local_field V f hf hw,rfl⟩,?_⟩
  have k := e f (v-w)
  rw [map_sub,Submodule.coe_sub] at k
  rw [dist_eq_norm]
  exact k.trans_lt ((mul_le_mul_of_nonneg_right c (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' d).mp h))

#print axioms EuclideanTotal.near
#print axioms EuclideanTotal.reduce_bound
#print axioms EuclideanTotal.field_mem
end EuclideanTotal
