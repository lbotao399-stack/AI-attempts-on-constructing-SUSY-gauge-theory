import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Explicit actual completed quadratic saddle receiver. The
same augmented matrix yields exact energy minimizer on the
same finite joint field, with no convergence assertion. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

def rawTopNativeAugmentedEnergy432(Q:Matrix I I ℝ)(b p:I→ℝ):ℝ:=
  (1/2)*(p⬝ᵥ(Q*ᵥp))-b⬝ᵥp

theorem rawTopNativeAugmentedStationary432(Q:Matrix I I ℝ)(b:I→ℝ)(hQ:Q.PosDef):
    let p:=Q⁻¹*ᵥb
    Q*ᵥp=b∧∀w:I→ℝ,
      rawTopNativeAugmentedEnergy432 Q b w-rawTopNativeAugmentedEnergy432 Q b p=
        (1/2)*((w-p)⬝ᵥ(Q*ᵥ(w-p))):=by
  intro p
  have hp:Q*ᵥp=b:=by
    unfold p
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hQ.isUnit),one_mulVec]
  refine ⟨hp,?_⟩
  intro w
  have hsym:Qᵀ=Q:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  have hcross:p⬝ᵥ(Q*ᵥw)=b⬝ᵥw:=by
    rw [dotProduct_mulVec,←mulVec_transpose,hsym,hp]
  unfold rawTopNativeAugmentedEnergy432
  simp only [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,hp,hcross]
  rw [dotProduct_comm w b,dotProduct_comm b p]
  ring

theorem rawTopNativeAugmentedUnique432(Q:Matrix I I ℝ)(b:I→ℝ)(hQ:Q.PosDef):
    let p:=Q⁻¹*ᵥb
    ∀w:I→ℝ,w≠p → rawTopNativeAugmentedEnergy432 Q b p<rawTopNativeAugmentedEnergy432 Q b w:=by
  intro p w hw
  have h:= (rawTopNativeAugmentedStationary432 Q b hQ).2 w
  have hne:w-p≠0:=sub_ne_zero.mpr hw
  have hpos:0<(w-p)⬝ᵥ(Q*ᵥ(w-p)):=by
    simpa using hQ.dotProduct_mulVec_pos hne
  linarith only [h,hpos]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeAugmentedStationary432
#print axioms Step17Source.Occupied.Marked.rawTopNativeAugmentedUnique432
