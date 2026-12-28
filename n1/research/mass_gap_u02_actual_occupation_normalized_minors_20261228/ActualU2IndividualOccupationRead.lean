import XuGap.ActualU2ComplexOccupationPolynomial
import XuGap.ActualU2LabeledMinorOrbit
import XuGap.ActualU2RestrictedSquareCoefficient
namespace XuGap.ActualU2IndividualOccupationRead
noncomputable section
open scoped Matrix BigOperators
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicRowDilation
open ActualU2ComplexOccupationPolynomial ActualU2LabeledMinorOrbit ActualU2LabeledOccupationPolynomial
open ActualU2RestrictedSquareCoefficient MvPolynomial
variable {r s:ℕ}
def canonicalIndividual (W:QRows s r) (S:Finset (PairIndex s))
    (h:S.card=Fintype.card (PairIndex r)):QMat r:=
  complexSelected W (fun i=>(canonicalFrame (I:=PairIndex r) S h i).val)
def individualOccupationWeight (W:QRows s r) (S:Finset (PairIndex s)):ℂ:=
  if h:S.card=Fintype.card (PairIndex r) then
    star (canonicalIndividual W S h).det*(canonicalIndividual W S h).det
  else 0
theorem selectedRows_zero_noninjective (W:QRows s r) (f:PairIndex r→PairIndex s)
    (h:¬Function.Injective f):(complexSelected W f).det=0 := by
  rw [Function.Injective] at h
  push_neg at h
  obtain ⟨i,j,he,hn⟩:=h
  apply Matrix.det_zero_of_row_eq hn
  funext k
  simp [complexSelected,Matrix.submatrix_apply,he]
theorem selectedWeight_image (W:QRows s r) (f:PairIndex r→PairIndex s) (hf:Function.Injective f):
    star (complexSelected W f).det*(complexSelected W f).det=individualOccupationWeight W (Finset.univ.image f) := by
  let S:=Finset.univ.image f
  have hc:S.card=Fintype.card (PairIndex r) := by rw [Finset.card_image_of_injective _ hf,Finset.card_univ]
  let e:=canonicalFrame (I:=PairIndex r) S hc
  let ef:PairIndex r→↥S:=fun i=>⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hb:Function.Bijective ef := by
    refine ⟨fun i j he=>hf (congrArg Subtype.val he),?_⟩
    intro x
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp x.property
    exact ⟨i,Subtype.ext hi⟩
  let π:Equiv.Perm (PairIndex r):=(Equiv.ofBijective ef hb).trans e.symm
  have hm:complexSelected W f=(canonicalIndividual W S hc).submatrix π id := by
    ext i j
    change W (f i) j=W ((e (e.symm (ef i))).val) j
    rw [Equiv.apply_symm_apply]
  rw [show Finset.univ.image f=S from rfl,individualOccupationWeight,dif_pos hc,hm,Matrix.det_permute]
  let a:ℂ:=((Equiv.Perm.sign π:ℤ):ℂ)
  have ha:star a=a:=by simp [a]
  have hsign:a*a=1 := by
    have hh:((Equiv.Perm.sign π:ℤ)*(Equiv.Perm.sign π:ℤ))=1 := by
      rw [←Units.val_mul,Int.units_mul_self]
      rfl
    unfold a
    rw [←Int.cast_mul,hh,Int.cast_one]
  change star (a*(canonicalIndividual W S hc).det)*(a*(canonicalIndividual W S hc).det)=_
  rw [star_mul,ha]
  calc
    _ = (a*a)*(star (canonicalIndividual W S hc).det*(canonicalIndividual W S hc).det) := by ring
    _ = _ := by rw [hsign,one_mul]
def selectedPairExponent (S:Finset (PairIndex s)):Fin s→₀ℕ :=
  ∑ i∈S,Finsupp.single i.1 1
theorem selectedPairExponent_image (f:PairIndex r→PairIndex s) (hf:Function.Injective f):
    occurrenceExponent (fun i=>(f i).1)=selectedPairExponent (Finset.univ.image f) := by
  unfold occurrenceExponent selectedPairExponent
  rw [Finset.sum_image]
  exact fun i _ j _ h=>hf h
theorem complex_occupation_coefficient_read (W:QRows s r) (e:Fin s→₀ℕ):
    coeff e (complexOccupationPoly W)=
      ∑ S:Finset (PairIndex s),if S.card=Fintype.card (PairIndex r) ∧ selectedPairExponent S=e then individualOccupationWeight W S else 0 := by
  unfold complexOccupationPoly
  rw [coeff_C_mul]
  simp only [coeff_sum,coeff_monomial]
  let g:((PairIndex r)→PairIndex s)→ℂ:=fun f=>if occurrenceExponent (fun i=>(f i).1)=e then
    star (complexSelected W f).det*(complexSelected W f).det else 0
  have hn:∀ f,¬Function.Injective f→g f=0 := by
    intro f hf
    unfold g
    rw [selectedRows_zero_noninjective W f hf]
    simp
  let P:Finset (PairIndex s)→ℂ:=fun S=>if selectedPairExponent S=e then individualOccupationWeight W S else 0
  have hi:∀f,Function.Injective f→g f=P (Finset.univ.image f) := by
    intro f hf
    unfold g P
    rw [selectedPairExponent_image f hf,selectedWeight_image W f hf]
  have hsum:=labeled_sum_by_image g P hn hi
  have hcard:Fintype.card (PairIndex r)=r*2:=by simp [PairIndex]
  rw [hcard] at hsum
  have he:(∑ f:PairIndex r→PairIndex s,if occurrenceExponent (fun i=>(f i).1)=e then
      star (complexSelected W f).det*(complexSelected W f).det else 0)=(r*2).factorial •
      (∑ S:Finset (PairIndex s),if S.card=r*2 then P S else 0) := by
    simpa [g,nsmul_eq_mul] using hsum
  rw [he,nsmul_eq_mul,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (r*2)),one_mul,←hcard]
  apply Finset.sum_congr rfl
  intro S _
  unfold P
  split_ifs <;> simp_all
#print axioms selectedRows_zero_noninjective
#print axioms selectedWeight_image
#print axioms selectedPairExponent_image
#print axioms complex_occupation_coefficient_read
end
end XuGap.ActualU2IndividualOccupationRead
