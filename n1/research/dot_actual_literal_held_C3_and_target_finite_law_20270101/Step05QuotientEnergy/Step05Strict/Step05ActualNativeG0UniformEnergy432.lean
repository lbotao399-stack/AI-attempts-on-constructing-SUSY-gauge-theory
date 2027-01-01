import Step05ReboundOriginalL0Core432
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopActualG0MassFloor432(step:ActualOrdinaryHistoryStep)(q:RawTopOriginalGaugeSite432 N→ℝ):
    ((step.L:ℝ)⁻¹)^2*(∑x,q x^2)≤q⬝ᵥ(rawTopOriginalG0432 N step*ᵥq):=by
  unfold rawTopOriginalG0432
  rw [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    ←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  unfold dotProduct
  simp_rw [←pow_two]
  simp only [smul_eq_mul]
  have hn:0≤∑x,((rawTopOriginalRfine432 N*ᵥq) x)^2:=by positivity
  linarith

theorem rawTopActualG0UniformEnergy432(step:ActualOrdinaryHistoryStep)(q:RawTopOriginalGaugeSite432 N→ℝ):
    ∑x,q x^2≤(step.L:ℝ)^4*∑x,(rawTopOriginalG0432 N step*ᵥq) x^2:=by
  let a:=∑x:RawTopOriginalGaugeSite432 N,q x^2
  let b:=∑x:RawTopOriginalGaugeSite432 N,(rawTopOriginalG0432 N step*ᵥq) x^2
  let α:ℝ:=((step.L:ℝ)⁻¹)^2
  have ha:0≤a:=by unfold a;positivity
  have hb:0≤b:=by unfold b;positivity
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hα:0<α:=by unfold α;positivity
  have hfloor:α*a≤q⬝ᵥ(rawTopOriginalG0432 N step*ᵥq):=rawTopActualG0MassFloor432 N step q
  have hcs:(q⬝ᵥ(rawTopOriginalG0432 N step*ᵥq))^2≤a*b:=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (rawTopOriginalG0432 N step*ᵥq)
  have hc:(α*a)^2≤a*b:=
    (pow_le_pow_left₀ (mul_nonneg hα.le ha) hfloor 2).trans hcs
  have he:α^2*a≤b:=by
    by_cases h:a=0
    · simpa [h] using hb
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne ha (fun he=>h he.symm))
      nlinarith only [hc]
  change a≤(step.L:ℝ)^4*b
  have hαeq:α^2=((step.L:ℝ)^4)⁻¹:=by unfold α; rw [←pow_mul,inv_pow]
  rw [hαeq] at he
  simpa using (le_inv_mul_iff₀ (by positivity:(0:ℝ)<((step.L:ℝ)^4)⁻¹)).2 (by simpa using he)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualG0UniformEnergy432
