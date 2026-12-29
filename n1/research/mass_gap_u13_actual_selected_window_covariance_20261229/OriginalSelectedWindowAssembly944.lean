import XuGap.OriginalSelectedWindowBudget944
import XuGap.NativeStationaryInverseRow947

/-! November Lemma 10.6 window assembly. Every root reads its
own literal principal inverse column; all windows use same full
matrix coefficients. Global assembled row/column bounds follow
from pointwise inverse decay plus the actual finite lift packing. -/
noncomputable section
namespace XuGap
open Matrix
open scoped Matrix BigOperators
open ActualStationaryHessianRows948 NativeStationaryInverseRow947 ActualNativeHaarWeights
variable {I:Type*} [Fintype I] [DecidableEq I]

def originalSelectedLiteralColumn944 (A:Matrix I I ℂ) (O:I→Finset I) (h:∀ j,j∈O j)
    (j:I) (i:O j):ℂ :=
  ((A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))⁻¹) i ⟨j,h j⟩

omit [Fintype I] in
theorem originalSelectedLiteralSolve944 (A:Matrix I I ℂ) (O:I→Finset I) (h:∀ j,j∈O j)
    (hInv:∀ j, IsUnit ((A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))).det) :
    ∀ j,(A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val))*ᵥ
      originalSelectedLiteralColumn944 A O h j=Pi.single ⟨j,h j⟩ 1 := by
  intro j
  let B:=A.submatrix (fun k:O j=>k.val) (fun k:O j=>k.val)
  have hh:B*B⁻¹=1:=Matrix.mul_nonsing_inv B (hInv j)
  have he:originalSelectedLiteralColumn944 A O h j=B⁻¹*ᵥ Pi.single ⟨j,h j⟩ 1:=by
    funext i
    simp [originalSelectedLiteralColumn944,B,Matrix.mulVec_single_one]
  rw [he,Matrix.mulVec_mulVec,hh,Matrix.one_mulVec]

omit [Fintype I] in
theorem originalSelectedAssembledEntry944 (A:Matrix I I ℂ) (O:I→Finset I) (h:∀ j,j∈O j)
    (d:I→I→ℝ) (γ c:ℝ) (hγ:0<γ)
    (hEntries:∀ j (i:O j),‖originalSelectedLiteralColumn944 A O h j i‖≤
      (2/γ)*Real.exp (-c*d i.val j)) :
    ∀ i j,‖selectedWindowColumn944 O (originalSelectedLiteralColumn944 A O h) i j‖≤
      (2/γ)*Real.exp (-c*d i j) := by
  intro i j
  by_cases hi:i∈O j
  · simp only [selectedWindowColumn944,dif_pos hi]
    exact hEntries j ⟨i,hi⟩
  · simp [selectedWindowColumn944,hi]
    positivity

theorem originalSelectedAssembledWeights944 (A:Matrix I I ℂ) (O:I→Finset I) (h:∀ j,j∈O j)
    (d:I→I→ℝ) (γ c a:ℝ) (hγ:0<γ) (ha:a<c) (hs:∀ i j,d i j=d j i)
    (hEntries:∀ j (i:O j),‖originalSelectedLiteralColumn944 A O h j i‖≤
      (2/γ)*Real.exp (-c*d i.val j))
    (m:ℕ) (f:I→I→Fin m×Index) (hf:∀ o,Function.Injective (f o))
    (hm:∀ o i,indexLength (f o i).2≤4*d o i) :
    let R:=selectedWindowColumn944 O (originalSelectedLiteralColumn944 A O h)
    let D:=(2/γ)*(m:ℝ)*(∑' u:Index,inverseEnvelope ((c-a)/4) u)
    row (expWeight d a id id) R D ∧ col (expWeight d a id id) R D := by
  intro R D
  have he:=originalSelectedAssembledEntry944 A O h d γ c hγ hEntries
  exact ⟨fun o=>inverse_row_decay d c a γ ha hγ R he m o (f o) (hf o) (hm o),
    fun o=>inverse_col_decay d c a γ ha hγ R he hs m o (f o) (hf o) (hm o)⟩

#print axioms originalSelectedLiteralSolve944
#print axioms originalSelectedAssembledEntry944
#print axioms originalSelectedAssembledWeights944
end XuGap
