import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite rank witnesses for a family of tests

To certify at least k independent directions in a finite space, at
most k tests from an arbitrarily large family are needed. No analytic
limit or compactness on the parameter set is used.
-/

namespace SectorGap.FiniteRank
open Module

noncomputable section
variable {I V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (F : I → Submodule ℂ V)

def cut (s : Finset I) : Submodule ℂ V := ⨅ i ∈ s, F i

def Tests (k : ℕ) : Prop :=
  ∃ s : Finset I, s.card ≤ k ∧ k + finrank ℂ (cut F s) ≤ finrank ℂ V

theorem exact_test (k : ℕ) :
    Tests F k ↔ k + finrank ℂ ↥(⨅ i, F i) ≤ finrank ℂ V := by
  classical
  constructor
  · rintro ⟨s,_,hs⟩
    have incl : (⨅ i, F i) ≤ cut F s := le_iInf fun i => le_iInf fun _ => iInf_le F i
    exact (Nat.add_le_add_left (Submodule.finrank_mono incl) k).trans hs
  induction k with
  | zero =>
    intro _
    exact ⟨∅,by simp,by simpa using (cut F ∅).finrank_le⟩
  | succ k ih =>
    intro h
    obtain ⟨s,a,b⟩ := ih (by omega)
    by_cases early : k+1 + finrank ℂ (cut F s) ≤ finrank ℂ V
    · exact ⟨s,Nat.le.step a,early⟩
    have grow : ∃ i, ¬cut F s ≤ F i := by
      by_contra miss
      have d := Submodule.finrank_mono (show cut F s ≤ ⨅ i, F i from
        le_iInf fun i => not_not.mp fun m => miss ⟨i,m⟩)
      omega
    obtain ⟨i,hi⟩ := grow
    have strict : cut F (insert i s) < cut F s := by
      refine lt_of_le_of_ne ?_ ?_
      · exact le_iInf fun j => le_iInf fun hj =>
          iInf₂_le j (Finset.mem_insert_of_mem hj)
      · exact fun z => hi (z.ge.trans (iInf₂_le i (Finset.mem_insert_self i s)))
    have d := Submodule.finrank_lt_finrank_of_lt strict
    exact ⟨insert i s,(Finset.card_insert_le i s).trans (Nat.succ_le_succ a),by omega⟩

/-- Numerical form of the frame constraint, including the original
label kernel on the dimension subspace. -/
theorem count {U W : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (D : Submodule ℂ U) [FiniteDimensional ℂ D]
    (f : U →ₗ[ℂ] W) {A : Submodule ℂ W} (a : A = D.map f) {k : ℕ}
    (j : A ≃ₗ[ℂ] EuclideanSpace ℂ (Fin k)) :
    k + finrank ℂ ((LinearMap.ker f).comap D.subtype) = finrank ℂ D := by
  have rank : finrank ℂ A = k := by simpa using j.finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker (f.comp D.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,← a,rank,LinearMap.ker_comp] at h
  exact h

/-- A linear lift, separated by the test family, supplies finite
witnesses for the entire dimension of its domain. -/
theorem of_lift {U : Type*} [AddCommGroup U] [Module ℂ U] (L : U →ₗ[ℂ] V)
    (h : ∀ x, (∀ i, L x ∈ F i) → x = 0) : Tests F (finrank ℂ U) := by
  let K := ⨅ i, F i
  have inj : Function.Injective (K.mkQ ∘ₗ L) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    change L x ∈ LinearMap.ker K.mkQ at hx
    rw [Submodule.ker_mkQ] at hx
    exact h x ((Submodule.mem_iInf F).mp hx)
  exact (exact_test F _).mpr ((Nat.add_le_add_right
    (LinearMap.finrank_le_finrank_of_injective inj) _).trans_eq K.finrank_quotient_add_finrank)

/-- A separating lift for any space of the requested size. The
joint rank can be strictly larger than the requested size. -/
theorem lift_of_tests (U : Type*) [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (g : Tests F (finrank ℂ U)) :
    ∃ L : U →ₗ[ℂ] V, ∀ x, (∀ i, L x ∈ F i) → x = 0 := by
  let K := ⨅ i, F i
  have rank : finrank ℂ U ≤ finrank ℂ (V ⧸ K) := by
    apply Nat.le_of_add_le_add_right (b := finrank ℂ K)
    rw [K.finrank_quotient_add_finrank]
    exact (exact_test F _).mp g
  obtain ⟨a,ha⟩ := exists_linearIndependent_of_le_finrank rank
  let S := Submodule.span ℂ (Set.range a)
  have size : finrank ℂ U = finrank ℂ S := by
    unfold S
    rw [finrank_span_eq_card ha,Fintype.card_fin]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq size
  obtain ⟨R,hR⟩ := K.mkQ.exists_rightInverse_of_surjective K.range_mkQ
  refine ⟨R ∘ₗ S.subtype ∘ₗ e.toLinearMap,fun x hx => ?_⟩
  have z : R (e x) ∈ LinearMap.ker K.mkQ := by
    rw [Submodule.ker_mkQ]
    exact (Submodule.mem_iInf F).mpr hx
  rw [LinearMap.mem_ker,← LinearMap.comp_apply,hR,LinearMap.id_apply] at z
  exact e.map_eq_zero_iff.mp (Subtype.ext z)

/-- Finite sampling loses no directions, even when each test returns
many components. -/
theorem finite_detect (h : ∀ x, (∀ i, x ∈ F i) → x = 0) :
    ∃ s : Finset I, s.card ≤ finrank ℂ V ∧ ∀ x, (∀ i ∈ s, x ∈ F i) → x = 0 := by
  obtain ⟨s,b,r⟩ := of_lift F LinearMap.id h
  have z : cut F s = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  refine ⟨s,b,fun x hx => ?_⟩
  have hx' : x ∈ cut F s :=
    (Submodule.mem_iInf _).mpr fun i => (Submodule.mem_iInf _).mpr (hx i)
  rwa [z,Submodule.mem_bot] at hx'

end
end SectorGap.FiniteRank

#print axioms SectorGap.FiniteRank.exact_test
#print axioms SectorGap.FiniteRank.count
#print axioms SectorGap.FiniteRank.of_lift
#print axioms SectorGap.FiniteRank.lift_of_tests
#print axioms SectorGap.FiniteRank.finite_detect
