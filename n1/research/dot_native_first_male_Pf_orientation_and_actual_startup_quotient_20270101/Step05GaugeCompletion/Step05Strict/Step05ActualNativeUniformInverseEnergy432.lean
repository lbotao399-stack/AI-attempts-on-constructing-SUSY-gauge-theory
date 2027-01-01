import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-! A finite real quadratic mass floor controls the inverse on the
same full vector space. No dimension factor enters. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

theorem rawTopNativeUniformInverseEnergy432(Q:Matrix I I ℝ)(hQ:IsUnit Q.det)
    (B:ℝ)(hB:0≤B)(hf:∀p:I→ℝ,∑i,p i^2≤B*(p⬝ᵥ(Q*ᵥp))):
    ∀v:I→ℝ,∑i,(Q⁻¹*ᵥv) i^2≤B^2*∑i,v i^2:=by
  intro v
  let p:=Q⁻¹*ᵥv
  let a:=∑i,p i^2
  let b:=∑i,v i^2
  have hq:Q*ᵥp=v:=by
    unfold p
    rw [mulVec_mulVec,mul_nonsing_inv _ hQ,one_mulVec]
  have ha:0≤a:=by unfold a;positivity
  have hb:0≤b:=by unfold b;positivity
  have hfloor:a≤B*(p⬝ᵥv):=by simpa [a,hq] using hf p
  have hcs:(p⬝ᵥv)^2≤a*b:=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p v
  have hsq:a^2≤B^2*(a*b):=by
    calc
      _≤(B*(p⬝ᵥv))^2:=pow_le_pow_left₀ ha hfloor 2
      _=B^2*(p⬝ᵥv)^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_left hcs (sq_nonneg B)
  change a≤B^2*b
  by_cases h:a=0
  · rw [h];positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ha (fun e=>h e.symm))
    nlinarith only [hsq]
end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.rawTopNativeUniformInverseEnergy432
