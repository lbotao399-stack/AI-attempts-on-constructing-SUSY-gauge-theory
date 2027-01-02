import SeaSource
import YM.CF.Fock.PfMinor

/-!
# Absolute Berezin coefficients as complementary Pfaffian minors

Use pure creators for the inserted word and a pair wave for the Gaussian.
The top slot evaluates the oriented Berezin integral up to a single unit
scalar. A word with distinct indices deletes exactly those indices from
the top slot. This also applies when the unmarked Gaussian is singular.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] opCStarAlgebra
variable {n : Type*} [LinearOrder n] [Fintype n] {A : Op n}

/-- The exterior algebra acts here by creation alone. -/
def creationSource : Grass n →ₐ[ℂ] FC n :=
  ExteriorAlgebra.lift ℂ ⟨creators,fun v => create_sq (WithLp.toLp 2 v)⟩

theorem creation_vector (v : n → ℂ) :
    creationSource (ExteriorAlgebra.ι ℂ v) = creators v :=
  ExteriorAlgebra.lift_ι_apply ℂ _ _ _

theorem creation_gen (p : n) : creationSource (gen p) = put p := by
  rw [gen,creation_vector]
  change (∑ i, (Pi.single p (1 : ℂ) : n → ℂ) i • put i) = _
  simp [Pi.single_apply,ite_smul]

private theorem creation_slope (hA : Aᵀ = -A) (p : n) :
    creationSource (slopeForm A p) = -coupleRow A p := by
  rw [slope_vector hA,creation_vector,mulVec_single_one]
  change (∑ i, A i p • put i) = _
  have e (i : n) : A i p = -A p i := congrArg (fun M : Op n => M p i) hA
  simp only [e,neg_smul,Finset.sum_neg_distrib,coupleRow]

/-- Signed formula before removing the orientation of the top product. -/
theorem creation_reading (hA : Aᵀ = -A) (x : Grass n) :
    (acts (creationSource x) (pairWave A)).ofLp univ =
      (acts (creationSource Paper.top) (pairWave A)).ofLp univ *
      berezinOn (gaussianOn A * x) := by
  rw [← basis_inner,← basis_inner]
  refine source_from_car A creationSource (reading (basisKet univ) (pairWave A))
    takeF ?_ ?_ ?_ x
  · intro p q
    rw [creation_gen,mixed]
  · intro p y
    change inner ℂ (basisKet univ) (acts _ (pairWave A)) = 0
    rw [act_mul,basis_inner,take_row,if_pos (mem_univ p)]
  · intro p y
    change inner ℂ (basisKet univ) (acts _ (pairWave A)) = 0
    rw [creation_slope hA,act_mul,act_add,act_neg,YM.CF.Fock.pull hA,add_neg_cancel,
      map_zero,inner_zero_right]

private theorem creation_delete (l : List n) (hl : l.Nodup) (x : Wave n)
    (t : Finset n) (ht : l.toFinset ⊆ t) :
    ‖(acts (creationSource (word l)) x).ofLp t‖ = ‖x.ofLp (t \ l.toFinset)‖ := by
  induction l generalizing t with
  | nil => simp [word]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hit : i ∈ t := ht (by simp)
    have he : l.toFinset ⊆ t.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_,ht (by simp [List.mem_toFinset.mp hj])⟩
      exact fun h => hi (h ▸ List.mem_toFinset.mp hj)
    have eq : t.erase i \ l.toFinset = t \ (i :: l).toFinset := by
      ext j
      simp
      tauto
    rw [show word (i :: l) = gen i * word l from rfl,map_mul,creation_gen,act_mul,
      put_row,if_pos hit,norm_mul,show ‖parity i t‖ = 1 by simp [parity],
      one_mul,ih hn _ he,eq]

private theorem creation_top_norm (A : Op n) :
    ‖(acts (creationSource Paper.top) (pairWave A)).ofLp univ‖ = 1 := by
  let l := List.ofFn (Fintype.equivFin n).symm
  have hn : l.Nodup := List.nodup_ofFn.mpr (Fintype.equivFin n).symm.injective
  have hs : l.toFinset = univ := Finset.eq_univ_of_forall fun p =>
    List.mem_toFinset.mpr (mem_top p)
  rw [Paper.top,creation_delete l hn _ _ (Finset.subset_univ _),hs,
    sdiff_self]
  change ‖(pairWave A).ofLp ∅‖ = 1
  rw [paired_vac,norm_one]

/-- The normalization of the pair-wave coefficient already contains the
factorial and powers of two from the exponential. -/
theorem berezin_pf_norm (hA : Aᵀ = -A) (l : List n) (hl : l.Nodup) :
    ‖berezinOn (gaussianOn A * word l)‖ = ‖pf A (univ \ l.toFinset)‖ := by
  have h := congrArg norm (creation_reading hA (word l))
  rw [norm_mul,creation_top_norm,one_mul,
    creation_delete l hl _ _ (Finset.subset_univ _)] at h
  exact h.symm

/-- The square of the absolute marked integral is the absolute value of
a diagonal entry on the complementary exterior degree. -/
theorem berezin_minor (hA : Aᵀ = -A) (l : List n) :
    ‖berezinOn (gaussianOn A * word l)‖ = 0 ∨
    ∃ s : Finset n, Fintype.card n - s.card = l.length ∧
      ‖berezinOn (gaussianOn A * word l)‖ ^ 2 = ‖quant A s s‖ := by
  by_cases hl : l.Nodup
  · refine Or.inr ⟨univ \ l.toFinset,?_,?_⟩
    · have h := Finset.card_le_univ l.toFinset
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
        Nat.sub_sub_self h,List.toFinset_card_of_nodup hl]
    · rw [berezin_pf_norm hA l hl,← norm_pow,pf_square _ _ hA]
  · left
    rw [word_repeat hl,mul_zero,map_zero,norm_zero]

end Paper.Occupied
