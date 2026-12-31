import ThermalWords.Eliminate

/-! An arbitrary row can be concentrated in one free slot while every protected coordinate remains fixed. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}

theorem mul_unitary {R : Kernel N} (h : star T * T = 1) (g : star R * R = 1) :
    star (T * R) * (T * R) = 1 := by
  rw [star_mul,mul_assoc,← mul_assoc (star T),h,one_mul,g]

theorem mul_fixed {R : Kernel N} (h : ∀ c, T b c = basisRow b c)
    (g : ∀ c, R b c = basisRow b c) (c : Fin N) :
    (T * R) b c = basisRow b c := by
  rw [Matrix.mul_apply]
  simp only [h,basisRow,ite_mul,one_mul,zero_mul]
  simpa using g c

theorem zero_columns (X : Kernel N) (b p : Fin N) (s : Finset (Fin N)) (hp : p ∉ s) :
    ∃ T : Kernel N, star T * T = 1 ∧
      (∀ r, r ≠ p → r ∉ s → ∀ c, T r c = basisRow r c) ∧
      ∀ c ∈ s, (X*T) b c = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,fun r _ _ c => Matrix.one_apply,by simp⟩
  | @insert j s hj ih =>
    rw [Finset.mem_insert,not_or] at hp
    obtain ⟨T,t,fix,h⟩ := ih hp.2
    by_cases q : (X*T) b j = 0
    · refine ⟨T,t,fun r hr hg => fix r hr (fun v => hg (Finset.mem_insert_of_mem v)),?_⟩
      exact (Finset.forall_mem_insert _ _ _).mpr ⟨q,h⟩
    obtain ⟨R,g,f,a,e⟩ := eliminate _ b hp.1 q
    refine ⟨T*R,mul_unitary t g,?_,?_⟩
    · intro r hr hg
      rw [Finset.mem_insert,not_or] at hg
      exact mul_fixed (fix r hr hg.2) (f r hr hg.1)
    · rw [← mul_assoc]
      rw [Finset.forall_mem_insert]
      refine ⟨e,?_⟩
      intro c hc
      exact (a c (fun cp => hp.2 (cp ▸ hc)) (fun cj => hj (cj ▸ hc))).trans (h _ hc)

#print axioms ThermalWords.mul_unitary
#print axioms ThermalWords.mul_fixed
#print axioms ThermalWords.zero_columns

end ThermalWords
end
