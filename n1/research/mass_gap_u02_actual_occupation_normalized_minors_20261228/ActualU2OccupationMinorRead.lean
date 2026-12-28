import XuGap.ActualU2OccupationSubsetCoefficient
namespace XuGap.ActualU2OccupationMinorRead
noncomputable section
open scoped Matrix BigOperators
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicGramPf ActualU2QuaternionicRowDilation
open ActualU2GramPfWedgeExpansion ActualU2LabeledOccupationPolynomial ActualU2PairedMinorPositive ActualU2OccupationSubsetCoefficient
variable {r s:ℕ}
theorem weighted_gram_selected (W:QRows s r) (f:Fin r→Fin s) (hf:Function.Injective f):
    gramWeighted W (fun a=>if a∈Finset.univ.image f then (1:ℂ) else 0)=
      (pairedSelect W f)ᴴ*pairedSelect W f := by
  ext i j
  unfold gramWeighted
  simp only [Matrix.mul_apply,weightedPairs,Matrix.conjTranspose_apply,pairedSelect,Matrix.submatrix_apply,id_eq]
  simp only [Matrix.diagonal_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Matrix.diagonal_apply]
  -- each finite row outside the selected image is multiplied by zero;
  -- each selected pair appears once because f is injective
  have hr (a:Fin s) :
      (∑ b:Fin 2,(if a∈Finset.univ.image f then star (W (a,b) i) else 0)*W (a,b) j)=
        if a∈Finset.univ.image f then ∑ b:Fin 2,star (W (a,b) i)*W (a,b) j else 0 := by
    by_cases h:a∈Finset.univ.image f <;> simp [h]
  simp_rw [hr]
  rw [←Finset.sum_filter]
  have he:Finset.univ.filter (fun a:Fin s=>a∈Finset.univ.image f)=Finset.univ.image f := by ext a; simp
  rw [he,Finset.sum_image]
  exact fun a _ b _ hab=>hf hab
theorem actual_complete_minor_coefficient (W:QRows s r) (h:qRect W=W) (f:Fin r→Fin s) (hf:Function.Injective f):
    pairedOccupationCoefficient W (Finset.univ.image f)=(pairedSelect W f).det := by
  have hc:(Finset.univ.image f).card=r := by rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  rw [←occupation_subset_eval W _ hc,occupationPoly_eval W h,weighted_gram_selected W f hf]
  exact quaternionic_gram_pf_complete_minor _ (pairedSelect_quaternionic W h f)
#print axioms weighted_gram_selected
#print axioms actual_complete_minor_coefficient
end
end XuGap.ActualU2OccupationMinorRead
