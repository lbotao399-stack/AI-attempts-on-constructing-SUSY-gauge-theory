import ExactContacts.JetSpan

/-! # Comparison by two finite families of physical measurements -/

noncomputable section
open Function Module
namespace ExactContacts.Jet

variable {V I J : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : I → Dual ℂ V} {B : J → Dual ℂ V} {m k : ℕ} {u : Fin m → I} {v : Fin k → J}

def Descends (A : I → Dual ℂ V) (B : J → Dual ℂ V) :=
  ∀ x, (∀ i, A i x = 0) → ∀ j, B j x = 0

omit [FiniteDimensional ℂ V] in
theorem BasisRows.detect (a : BasisRows A u) (x : V) :
    (∀ s, A (u s) x = 0) ↔ ∀ i, A i x = 0 := by
  rw [← kill_iff A x]
  exact (kill_iff (A ∘ u) x).symm.trans (by rw [a.2.2])

def MatrixTest (A : I → Dual ℂ V) (B : J → Dual ℂ V) (u : Fin m → I) (v : Fin k → J) :=
  ∃ T : Matrix (Fin k) (Fin m) ℂ, ∀ j, ∑ i, T j i • A (u i) = B (v j)

theorem criterion (a : BasisRows A u) (b : BasisRows B v) :
    Descends A B ↔ MatrixTest A B u v := by
  constructor
  · intro h
    have m' (j) : B (v j) ∈ Submodule.span ℂ (Set.range (A ∘ u)) := by
      rw [a.2.2,span_iff]
      exact fun x z => h x z _
    choose T t using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (m' j)
    exact ⟨T,t⟩
  rintro ⟨T,t⟩ x h
  apply (b.detect x).mp
  intro j
  rw [← t,LinearMap.sum_apply]
  simp only [LinearMap.smul_apply,h,smul_zero,Finset.sum_const_zero]

omit [FiniteDimensional ℂ V] in
theorem unique (a : BasisRows A u) {T S : Matrix (Fin k) (Fin m) ℂ}
    (t : ∀ j, ∑ i, T j i • A (u i) = B (v j))
    (s : ∀ j, ∑ i, S j i • A (u i) = B (v j)) : T = S := by
  ext j i
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp a.2.1 (fun r => T j r - S j r) _ i
  simp only [Function.comp_apply,sub_smul,Finset.sum_sub_distrib,t,s,sub_self]

end ExactContacts.Jet
