import SpcClaim

/-! Continuity in one test slot with the remaining ordered fields fixed. -/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ContDiff SchwartzMap InnerProductSpace
open GoT GoT.Theory SpacetimeMixing MixedVacuum SectorValue
namespace SectorSeparable
variable {T : Theory}

theorem word_bound (b : EnergyBound T) (p : List (T.L × Test)) (k : ℕ) :
    ∃ (K : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ v,
      ‖(T.U.energy k (word T p v) : T.H)‖ ≤ D * ‖(T.U.energy K v : T.H)‖ := by
  induction p generalizing k with
  | nil => exact ⟨k,1,zero_le_one,fun _ => by rw [one_mul]; exact le_rfl⟩
  | cons x p ih =>
    obtain ⟨N,e⟩ := b x.1
    obtain ⟨C,s,h⟩ := e k
    let z := s.sup (schwartzSeminormFamily ℂ E4 ℂ) x.2
    have hz : 0 ≤ z := apply_nonneg _ _
    obtain ⟨K,D,d,r⟩ := ih (k+N)
    refine ⟨K,|C| * z * D,by positivity,fun v => ?_⟩
    refine (h x.2 (word T p v)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hz)
      (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left (r v) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)

theorem slot (b : EnergyBound T) (p : List (T.L × Test)) (k : ℕ)
    (V : T.L) (v : T.U.smooth) :
    Continuous fun f : Test => (T.U.energy k (word T p (T.field V f v)) : T.H) := by
  obtain ⟨K,D,d,r⟩ := word_bound b p k
  obtain ⟨N,e⟩ := b V
  obtain ⟨C,s,h⟩ := e K
  have bound (f : Test) :
      ‖(T.U.energy k (word T p (T.field V f v)) : T.H)‖ ≤
      (D * |C| * ‖(T.U.energy (K+N) v : T.H)‖) * s.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
    refine (r _).trans ((mul_le_mul_of_nonneg_left (h f v) d).trans ?_)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _)) (norm_nonneg _)) d).trans_eq ?_
    ring
  exact (SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℂ)
    (fun f : Test => (T.U.energy k (word T p (T.field V f v)) : T.H))
    (fun f g => by simp only [map_add,LinearMap.add_apply,Submodule.coe_add])
    (fun a f => by simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,RingHom.id_apply])
    ⟨s,_,by positivity,bound⟩).continuous

#print axioms SectorSeparable.word_bound
#print axioms SectorSeparable.slot
end SectorSeparable
