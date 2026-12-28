import PairedColumns

/-!
# Coordinates on each paired reading without any frame hypothesis
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Module Submodule
open XuGap.ActualU2QuaternionicBasis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {J : E → E} {S : Submodule ℂ E} {L : List (E × E)}
variable {m : ℕ}

def lineOrder (m : ℕ) : Lines m ≃ Fin (m*2) :=
  Fintype.equivFinOfCardEq (by simp [Lines])

structure PairBasis (J : E → E) (S : Submodule ℂ E) (m : ℕ) where
  v : Fin (m*2) → E
  orth : Orthonormal ℂ v
  full : span ℂ (Set.range v) = S
  paired : ∀ i : Fin m, v (lineOrder m (i,1)) = J (v (lineOrder m (i,0)))

theorem basis_of_list (h : GoodPairs (fun u => -J u) S L) : Nonempty (PairBasis J S L.length) := by
  let e := lineOrder L.length
  refine ⟨⟨pairColumn L ∘ e.symm, (pairs_orthonormal h).comp _ e.symm.injective, ?_, ?_⟩⟩
  · rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,pair_span h]
  · intro i
    change pairColumn L (e.symm (e (i,1))) = J (pairColumn L (e.symm (e (i,0))))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,get_pair h,neg_neg]

theorem basis_exists [FiniteDimensional ℂ E] (J : E → E)
    (sq : ∀ u, J (J u) = -u) (neg : ∀ u, J (-u) = -J u)
    (anti : ∀ u v, ⟪J u,J v⟫_ℂ = star ⟪u,v⟫_ℂ)
    (S : Submodule ℂ E) (stable : ∀ u ∈ S, J u ∈ S) :
    ∃ m : ℕ, finrank ℂ S = m*2 ∧ Nonempty (PairBasis J S m) := by
  obtain ⟨l,h⟩ := quaternionic_basis_exists (fun u => -J u)
    (fun u => by simp [neg,sq]) (fun u => by simp [neg])
    (fun u v => by simp [anti]) S (fun u p => S.neg_mem (stable u p))
  exact ⟨l.length,pair_dimension h,basis_of_list h⟩

variable (p : PairBasis J S m)

def PairBasis.expand (p : PairBasis J S m) := Fintype.linearCombination ℂ p.v

theorem expand_range : LinearMap.range p.expand = S := by
  rw [PairBasis.expand,Fintype.range_linearCombination,p.full]

theorem expand_single (i : Fin (m*2)) : p.expand (Pi.single i 1) = p.v i := by
  rw [PairBasis.expand,Fintype.linearCombination_apply_single,one_smul]

theorem expand_coeff (i : Fin (m*2)) (v : Fin (m*2) → ℂ) :
    ⟪p.v i,p.expand v⟫_ℂ = v i := by
  rw [PairBasis.expand,Fintype.linearCombination_apply,inner_sum]
  simp [inner_smul_right,orthonormal_iff_ite.mp p.orth]

theorem expand_injective : Function.Injective p.expand := by
  intro v w h
  funext i
  rw [←expand_coeff p i v,h,expand_coeff]

theorem expand_norm (v : Fin (m*2) → ℂ) :
    (‖p.expand v‖:ℂ)^2 = ∑ i, star (v i) * v i := by
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (p.expand v)).symm.trans ?_
  conv_lhs => lhs; rw [PairBasis.expand,Fintype.linearCombination_apply]
  rw [sum_inner]
  simp only [inner_smul_left,expand_coeff]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.basis_of_list
#print axioms XuGap.MagneticGrid.basis_exists
#print axioms XuGap.MagneticGrid.expand_range
#print axioms XuGap.MagneticGrid.expand_single
#print axioms XuGap.MagneticGrid.expand_coeff
#print axioms XuGap.MagneticGrid.expand_injective
#print axioms XuGap.MagneticGrid.expand_norm
