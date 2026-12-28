import XuGap.SkewSaturation
import Mathlib.LinearAlgebra.Trace

/-!
# Two orthogonal projections with no commutation assumption

The common image and common kernel are counted independently. The
matrix stacking the two projection equations also computes the
dimension of the sum of their ranges.
-/

noncomputable section
open Matrix Module
open scoped ComplexOrder
namespace XuGap

variable {I : Type*} [Fintype I] {P Q : CBlock I}

def stackedMaps (P Q : CBlock I) : Matrix (I ⊕ I) I ℂ := Matrix.of (Sum.elim P Q)

theorem stackedMaps_ker (P Q : CBlock I) :
    LinearMap.ker (stackedMaps P Q).mulVecLin =
      LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin := by
  ext v
  simp only [Submodule.mem_inf,LinearMap.mem_ker,mulVecLin_apply]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),funext fun i => congrFun h (.inr i)⟩
  rintro ⟨hp,hq⟩
  funext i
  cases i with
  | inl i => exact congrFun hp i
  | inr i => exact congrFun hq i

theorem stackedMaps_gram (P Q : CBlock I) :
    (stackedMaps P Q)ᴴ * stackedMaps P Q = Pᴴ * P + Qᴴ * Q := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rfl

theorem stackedMaps_action (P Q : CBlock I) (w : I ⊕ I → ℂ) :
    (stackedMaps P Q)ᴴ *ᵥ w = Pᴴ *ᵥ (w ∘ Sum.inl) + Qᴴ *ᵥ (w ∘ Sum.inr) := by
  funext i
  rw [mulVec,dotProduct,Fintype.sum_sum_type]
  rfl

theorem stackedMaps_range (hp : Pᴴ = P) (hq : Qᴴ = Q) :
    LinearMap.range (stackedMaps P Q)ᴴ.mulVecLin =
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
  ext v
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,LinearMap.mem_range_self _ (w ∘ Sum.inl),
      _,LinearMap.mem_range_self _ (w ∘ Sum.inr),by
        rw [mulVecLin_apply,mulVecLin_apply,mulVecLin_apply,stackedMaps_action,hp,hq]⟩
  rintro ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩
  exact ⟨Sum.elim x y,by rw [mulVecLin_apply,stackedMaps_action,hp,hq]; rfl⟩

theorem stackedMaps_count (hp : Pᴴ = P) (hq : Qᴴ = Q) :
    finrank ℂ (LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin : Submodule ℂ _) +
    finrank ℂ (LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin : Submodule ℂ _) =
    Fintype.card I := by
  rw [← stackedMaps_range hp hq,← stackedMaps_ker]
  change (stackedMaps P Q)ᴴ.rank + _ = _
  rw [Matrix.rank_conjTranspose,Matrix.rank,LinearMap.finrank_range_add_finrank_ker,finrank_pi]

theorem sum_of_projections_ker (hp : Pᴴ = P) (hq : Qᴴ = Q)
    (hp' : P * P = P) (hq' : Q * Q = Q) :
    LinearMap.ker (P+Q).mulVecLin =
    LinearMap.ker P.mulVecLin ⊓ LinearMap.ker Q.mulVecLin := by
  have he := Matrix.ker_mulVecLin_conjTranspose_mul_self (stackedMaps P Q)
  rwa [stackedMaps_gram,hp,hq,hp',hq',stackedMaps_ker] at he

theorem projection_trace_card (hp : P * P = P) :
    P.trace = (finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) := by
  have he : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin := by
    constructor
    · exact fun x => LinearMap.mem_range_self _ x
    rintro _ ⟨x,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,hp]
  classical
  rw [← he.trace,LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I),
    LinearMap.toMatrix_eq_toMatrix',← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

end XuGap

#print axioms XuGap.stackedMaps_ker
#print axioms XuGap.stackedMaps_gram
#print axioms XuGap.stackedMaps_action
#print axioms XuGap.stackedMaps_range
#print axioms XuGap.stackedMaps_count
#print axioms XuGap.sum_of_projections_ker
#print axioms XuGap.projection_trace_card
