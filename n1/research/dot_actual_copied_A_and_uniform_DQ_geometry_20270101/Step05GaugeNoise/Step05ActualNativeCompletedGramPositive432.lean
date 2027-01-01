import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Same finite gauge-completion algebra: once the actual quadratic
row is positive semidefinite and its zero energy vectors are exactly
contained in the actual gauge image, the original gauge row closes
all remaining zero directions. No assertion of the physical kernel
is made by this receiver. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]

theorem rawTopActualCompletedGramPositive432 (Q:Matrix I I ℝ)(L:Matrix J I ℝ)(R:Matrix I J ℝ)
    (hQ:Q.PosSemidef)
    (hKer:∀v:I→ℝ,v ⬝ᵥ (Q *ᵥ v)=0→∃w:J→ℝ,R*ᵥw=v)
    (hLR:IsUnit (L*R).det):
    (Q+Lᵀ*L).PosDef:=by
  have hGram:(Lᵀ*L).PosSemidef:=by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self L
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (hQ.isHermitian.add hGram.isHermitian)
  intro v hv
  simp only [star_trivial,Matrix.add_mulVec,dotProduct_add]
  have hQ0:0≤v ⬝ᵥ (Q *ᵥ v):=by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg v
  have hL0:v ⬝ᵥ ((Lᵀ*L)*ᵥv)=(L*ᵥv) ⬝ᵥ (L*ᵥv):=by
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  rw [hL0]
  have hn:0≤(L*ᵥv) ⬝ᵥ (L*ᵥv):=Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
  by_contra! hsum
  have hqz:v ⬝ᵥ (Q*ᵥv)=0:=by linarith
  have hlz:(L*ᵥv) ⬝ᵥ (L*ᵥv)=0:=by linarith
  have hl:L*ᵥv=0:=dotProduct_self_eq_zero.mp hlz
  obtain ⟨w,hw⟩:=hKer v hqz
  have h0:(L*R)*ᵥw=0:=by rw [←Matrix.mulVec_mulVec,hw,hl]
  have h1:(L*R)⁻¹ *ᵥ ((L*R)*ᵥw)=0:=by simp [h0]
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hLR,Matrix.one_mulVec] at h1
  apply hv
  rw [←hw,h1,Matrix.mulVec_zero]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualCompletedGramPositive432
