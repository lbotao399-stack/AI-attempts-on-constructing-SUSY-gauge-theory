import WeightTurn.Symmetries

/-! Linear assembly over all weights using only the finite support of each label. The chosen upper bounds disappear from the formula. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (J : ℕ → Label →ₗ[ℂ] E)

def truncation (n : ℕ) : Label →ₗ[ℂ] E :=
  ∑ m ∈ Finset.range (n+1), (J m).comp (part m)

theorem truncation_apply (n : ℕ) (V : Label) :
    truncation J n V = ∑ m ∈ Finset.range (n+1), J m (part m V) := by
  simp [truncation,LinearMap.sum_apply]

theorem stable {V : Label} {n k : ℕ} (h : V ∈ Label.dim n) (e : n ≤ k) :
    truncation J k V = truncation J n V := by
  induction k, e using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih,truncation_apply,truncation_apply,Finset.sum_range_succ,
      part_zero h (Nat.lt_succ_of_le hk),map_zero,add_zero]

def sumAt (V : Label) := truncation J (exists_dim V).choose V

theorem computed {V : Label} {n : ℕ} (h : V ∈ Label.dim n) :
    sumAt J V = truncation J n V := by
  rcases le_total (exists_dim V).choose n with a|a
  · exact (stable J (exists_dim V).choose_spec a).symm
  · exact stable J h a

def combine : Label →ₗ[ℂ] E where
  toFun := sumAt J
  map_add' V W := by
    obtain ⟨n,h⟩ := exists_dim V
    obtain ⟨m,k⟩ := exists_dim W
    have hv := dim_mono (le_max_left n m) h
    have hw := dim_mono (le_max_right n m) k
    rw [computed J (add_mem hv hw),computed J hv,computed J hw,map_add]
  map_smul' c V := by
    obtain ⟨n,h⟩ := exists_dim V
    rw [computed J (Submodule.smul_mem _ c h),computed J h,map_smul]
    rfl

theorem combine_at {V : Label} {n : ℕ} (h : V ∈ Label.dim n) :
    combine J V = ∑ m ∈ Finset.range (n+1), J m (part m V) :=
  (computed J h).trans (truncation_apply _ _ _)

theorem combine_pure {d : ℕ} {V : Label} (h : PureWeight d V) :
    combine J V = J d V := by
  rw [combine_at J h.mem, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (Nat.lt_succ_self d))]
  · rw [show part d V = V from h]
  intro b _ hb
  have e : part b V = 0 :=
    (congrArg (part b) (show part d V = V from h).symm).trans
      ((part_part _ _ _).trans (if_neg (Ne.symm hb)))
  rw [e,map_zero]

end WeightTurn

#print axioms WeightTurn.truncation_apply
#print axioms WeightTurn.stable
#print axioms WeightTurn.computed
#print axioms WeightTurn.combine_at
#print axioms WeightTurn.combine_pure
