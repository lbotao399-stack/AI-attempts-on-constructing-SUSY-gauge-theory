import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic

/-! Original (11.6) smooth companion support. An actual chosen rare
variant is indexed by its physical representative, not by the number
of occurrences of its predicate. All repetitions keep their payload.
The distinct representative event for (12.9) follows from exact
vanishing on the good plateau. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
variable {ι κ χ O : Type} [Fintype χ] [DecidableEq O] [DecidableEq κ]

/-- One original first-rejected coordinate factor, with the actual
preceding profile factors from the same ordered list. -/
def originalSelectedRareVariant851 (pre : Finset O)
    (profile : O→(ι→ℝ)→ℂ) (o : O) (z : ι→ℝ) : ℂ :=
    (1-profile o z) * ∏ o'∈pre,profile o' z

omit [DecidableEq O] in
theorem originalSelectedRareVariantZero851
    (pre : Finset O) (profile : O→(ι→ℝ)→ℂ) (o : O) (z : ι→ℝ)
    (h : profile o z=1) : originalSelectedRareVariant851 pre profile o z=0 := by
  simp [originalSelectedRareVariant851,h]

/-- Required event is deduplicated by the actual selected occurrence key
image, not an assumption about independence. `e` is the actual physical
representative coordinate injection in the selected covariance roster. -/
theorem originalSelectedRareProductSupport851
    (selected : Finset O) (key : O→κ) (pre : O→Finset O)
    (profile : O→(ι→ℝ)→ℂ) (e : κ×χ↪ι) (R : ℝ) (z : ι→ℝ)
    (hplateau : ∀ o∈selected, (∑ c:χ,(z (e (key o,c)))^2)<R^2 → profile o z=1)
    (hfail : ¬ (∀ k∈selected.image key, R^2≤∑ c:χ,(z (e (k,c)))^2)) :
    (∏ o∈selected,originalSelectedRareVariant851 (pre o) profile o z)=0 := by
  classical
  push_neg at hfail
  obtain ⟨k,hk,hlt⟩:=hfail
  obtain ⟨o,ho,rfl⟩:=Finset.mem_image.mp hk
  rw [←Finset.mul_prod_erase selected (fun o=>originalSelectedRareVariant851 (pre o) profile o z) ho,
    originalSelectedRareVariantZero851 _ _ _ _ (hplateau o ho hlt),zero_mul]

#print axioms originalSelectedRareVariantZero851
#print axioms originalSelectedRareProductSupport851
end XuGap.NativeSchwartz
end
