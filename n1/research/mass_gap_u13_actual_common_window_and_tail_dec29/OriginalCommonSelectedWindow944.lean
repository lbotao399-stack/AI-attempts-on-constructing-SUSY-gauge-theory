import XuGap.OriginalSelectedPhysicalGram944
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Actual common lifted retained windows: after identifying every
crossing row and column on the enlarged nonwinding physical patch,
the literal principal Gram (and inverse and stationary row) is exactly
the same. Outside-row vanishing is explicit; no independently fitted
comparison precision and no global common gauge assumption. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I R RA RP:Type*} [Fintype I] [DecidableEq I] [Fintype R]
  [Fintype RA] [Fintype RP]

omit [Fintype I] [DecidableEq I] in
theorem originalCommonRetainedColumn944
    {J:Type*} [Fintype J] (e:R↪J) (L:Matrix J I ℝ)
    (hzero:∀ j∉Set.range e,∀ i,L j i=0) (i k:I):
    (Lᴴ*L) i k = ∑ r:R,L (e r) i * L (e r) k := by
  classical
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial]
  let W:Finset J := Finset.univ.map e
  let f : J→ℝ := fun j=>L j i*L j k
  change ∑ j:J,f j = ∑ r:R,f (e r)
  have h : ∑ j∈W,f j = ∑ j:J,f j :=
    Finset.sum_subset (Finset.subset_univ W) (fun j _ hj=>by
      have hje:j∉Set.range e := by
        intro h'
        obtain ⟨r,hr⟩:=h'
        exact hj (Finset.mem_map.mpr ⟨r,Finset.mem_univ _,hr⟩)
      unfold f
      rw [hzero j hje i,zero_mul])
  rw [←h]
  exact Finset.sum_map _ _ _

omit [Fintype I] [DecidableEq I] in
theorem originalCommonWindowGram944 (eA:R↪RA) (eP:R↪RP)
    (LA:Matrix RA I ℝ) (LP:Matrix RP I ℝ)
    (hA:∀ j∉Set.range eA,∀ i,LA j i=0)
    (hP:∀ j∉Set.range eP,∀ i,LP j i=0)
    (hrow:∀ r i,LA (eA r) i=LP (eP r) i) :
    LAᴴ*LA=LPᴴ*LP := by
  ext i k
  rw [originalCommonRetainedColumn944 eA LA hA i k,
    originalCommonRetainedColumn944 eP LP hP i k]
  simp only [hrow]

theorem originalCommonWindowInverse944 (eA:R↪RA) (eP:R↪RP)
    (LA:Matrix RA I ℝ) (LP:Matrix RP I ℝ)
    (hA:∀ j∉Set.range eA,∀ i,LA j i=0)
    (hP:∀ j∉Set.range eP,∀ i,LP j i=0)
    (hrow:∀ r i,LA (eA r) i=LP (eP r) i) :
    (LAᴴ*LA)⁻¹=(LPᴴ*LP)⁻¹ := by rw [originalCommonWindowGram944 eA eP LA LP hA hP hrow]

#print axioms originalCommonRetainedColumn944
#print axioms originalCommonWindowGram944
#print axioms originalCommonWindowInverse944
end
end XuGap
