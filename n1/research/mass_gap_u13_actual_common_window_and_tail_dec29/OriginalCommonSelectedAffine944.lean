import XuGap.OriginalCommonSelectedWindow944

/-! On the same actual lifted row roster, affine source L* f reads
the same local row source and stationary mean. Only retained crossing
rows contribute. -/
namespace XuGap
open Matrix
noncomputable section
variable {I R RA RP:Type*} [Fintype I] [DecidableEq I] [Fintype R]
  [Fintype RA] [Fintype RP]

omit [Fintype I] [DecidableEq I] in
theorem originalCommonRetainedAffine944
    {J:Type*} [Fintype J] (e:R↪J) (L:Matrix J I ℝ) (f:J→ℝ)
    (hzero:∀ j∉Set.range e,∀ i,L j i=0) (i:I):
    (Lᴴ*ᵥ f) i = ∑ r:R,L (e r) i * f (e r) := by
  classical
  simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,star_trivial]
  let W:Finset J := Finset.univ.map e
  let g : J→ℝ := fun j=>L j i*f j
  change ∑ j:J,g j = ∑ r:R,g (e r)
  have h : ∑ j∈W,g j = ∑ j:J,g j :=
    Finset.sum_subset (Finset.subset_univ W) (fun j _ hj=>by
      have hje:j∉Set.range e := by
        intro h'
        obtain ⟨r,hr⟩:=h'
        exact hj (Finset.mem_map.mpr ⟨r,Finset.mem_univ _,hr⟩)
      unfold g
      rw [hzero j hje i,zero_mul])
  rw [←h]
  exact Finset.sum_map _ _ _

omit [Fintype I] [DecidableEq I] in
theorem originalCommonWindowAffine944 (eA:R↪RA) (eP:R↪RP)
    (LA:Matrix RA I ℝ) (LP:Matrix RP I ℝ) (fA:RA→ℝ) (fP:RP→ℝ)
    (hA:∀ j∉Set.range eA,∀ i,LA j i=0)
    (hP:∀ j∉Set.range eP,∀ i,LP j i=0)
    (hrow:∀ r i,LA (eA r) i=LP (eP r) i)
    (hsource:∀ r,fA (eA r)=fP (eP r)) :
    LAᴴ*ᵥ fA=LPᴴ*ᵥ fP := by
  funext i
  rw [originalCommonRetainedAffine944 eA LA fA hA i,
    originalCommonRetainedAffine944 eP LP fP hP i]
  simp only [hrow,hsource]

theorem originalCommonWindowStationaryMean944 (eA:R↪RA) (eP:R↪RP)
    (LA:Matrix RA I ℝ) (LP:Matrix RP I ℝ) (fA:RA→ℝ) (fP:RP→ℝ)
    (hA:∀ j∉Set.range eA,∀ i,LA j i=0)
    (hP:∀ j∉Set.range eP,∀ i,LP j i=0)
    (hrow:∀ r i,LA (eA r) i=LP (eP r) i)
    (hsource:∀ r,fA (eA r)=fP (eP r)) :
    -((LAᴴ*LA)⁻¹ *ᵥ (LAᴴ*ᵥ fA))=
    -((LPᴴ*LP)⁻¹ *ᵥ (LPᴴ*ᵥ fP)) := by
  rw [originalCommonWindowInverse944 eA eP LA LP hA hP hrow,
    originalCommonWindowAffine944 eA eP LA LP fA fP hA hP hrow hsource]

#print axioms originalCommonRetainedAffine944
#print axioms originalCommonWindowAffine944
#print axioms originalCommonWindowStationaryMean944
end
end XuGap
