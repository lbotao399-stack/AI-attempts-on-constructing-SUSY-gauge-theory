import RadialRawColour

/-! Exact finite inverse preserves actual gauge-invariant filtered Raw.
No free EOM, no Haar average, and no change of raw color normalization. -/
noncomputable section
open scoped BigOperators
open LatticeGap
namespace LinearJets.RadialRaw

theorem countDim_one (n : ℕ) : countDim n 1 = rawDim n := by
  unfold countDim rawDim
  congr 1
  ext P
  constructor
  · rintro ⟨l,hw,hk,rfl⟩
    have hn : l ≠ [] := by
      intro h
      subst l
      simp at hk
    exact ⟨l,hn,hw,rfl⟩
  · rintro ⟨l,hn,hw,rfl⟩
    exact ⟨l,hw,by cases l <;> simp_all,rfl⟩

theorem expand_count {n k : ℕ} {P : Raw} (hP : P ∈ countDim n k) : expandL P ∈ countDim n k := by
  have h := correction_raises generator_raise hP
  have h' := countDim_mono (le_refl n) (Nat.le_succ k) h
  have e : expandL P = P-correction P := by simp [correction]
  rw [e]
  exact Submodule.sub_mem _ hP h'

theorem inverse_count {n k : ℕ} {P : Raw} (hP : P ∈ countDim n k) : inverseAt n P ∈ countDim n k := by
  unfold inverseAt
  simp only [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j hj => countDim_mono (le_refl n) (Nat.le_add_right k j)
    (correction_power_count generator_raise hP j)

theorem expand_poly {n : ℕ} {P : Raw} (h : P ∈ polyDim n) : expandL P ∈ polyDim n := by
  change P ∈ rawDim n ∧ ∀ u, turn u P=P at h
  change expandL P ∈ rawDim n ∧ ∀ u, turn u (expandL P)=expandL P
  constructor
  · rw [←countDim_one] at h ⊢
    exact expand_count h.1
  · intro u
    have t := DFunLike.congr_fun (turn_expand u) P
    change turn u (expandL P)=expandL (turn u P) at t
    rw [t,h.2 u]

theorem expand_onto_poly {n : ℕ} {Q : Raw} (h : Q ∈ polyDim n) :
    ∃ P ∈ polyDim n, expandL P=Q := by
  change Q ∈ rawDim n ∧ ∀ u, turn u Q=Q at h
  have hQ : Q ∈ countDim n 1 := by rwa [countDim_one]
  have zero := correction_nilpotent generator_raise (countDim_mono (le_refl n) (by decide : 0≤1) hQ)
  let P := inverseAt n Q
  have eq : expandL P=Q := inverse_left_at n Q zero
  refine ⟨P,?_,eq⟩
  change P ∈ rawDim n ∧ ∀ u, turn u P=P
  constructor
  · rw [←countDim_one]
    exact inverse_count hQ
  · intro u
    apply radial_expand_bijective.1
    have t := DFunLike.congr_fun (turn_expand u) P
    change turn u (expandL P)=expandL (turn u P) at t
    rw [←t,eq,h.2 u]

#print axioms LinearJets.RadialRaw.expand_count
#print axioms LinearJets.RadialRaw.expand_poly
#print axioms LinearJets.RadialRaw.expand_onto_poly
end LinearJets.RadialRaw
