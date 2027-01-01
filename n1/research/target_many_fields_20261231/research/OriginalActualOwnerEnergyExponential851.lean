import OriginalActualEnergyOccurrence851
import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Tactic.Linarith
/-! Literal current owner exponential for actual (10.9) raw labels,
selected affine subtraction, and positive mean square. The modulus
uses Re beta; no assertion of positivity of a complex reference measure. -/
namespace XuGap.ActualOwnerEnergyExponential851
open ActualSixPhysicalRows851 ActualEnergyOccurrence851
open scoped BigOperators
noncomputable section
variable {X Seed F B C K A H:Type}
  [Fintype Seed] [Fintype F] [Fintype B] [Fintype C] [Fintype K] [Fintype A] [Fintype H] [DecidableEq C]

/-- Same actual H200 owner anchor membership: one true originating
component worth of seed endpoint site rosters and physical distance.
The supplied owner is the actual 500r connected component. -/
def ownerH200 (site:Seed→Finset X)(inOwner:Seed→Bool)(dist:X→X→ℝ)(r:ℝ)(x:X):Bool:=by
  classical
  exact decide (∃ s, inOwner s=true ∧ ∃ y∈site s,dist x y≤200*r)

def ownerRows (own:X→Bool)(anchor:EnergyRow H F B C K A→X):Finset (EnergyRow H F B C K A):=by
  classical
  exact Finset.univ.filter (fun l=>own (anchor l)=true)

theorem sumOwnerRows (own:X→Bool)(anchor:EnergyRow H F B C K A→X)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ):
    ∑ l∈ownerRows own anchor,energyValue D w selected cur mean l=
      ownerEnergy own anchor D w selected cur mean:=by
  classical
  unfold ownerRows ownerEnergy
  rw [Finset.sum_filter]

theorem exactOwnerProduct (own:X→Bool)(anchor:EnergyRow H F B C K A→X)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ):
    (∏ l∈ownerRows own anchor,Complex.exp (-β*(energyValue D w selected cur mean l:ℂ)))=
      Complex.exp (-β*(ownerEnergy own anchor D w selected cur mean:ℂ)):=by
  rw [←Complex.exp_sum,←Finset.mul_sum,←Complex.ofReal_sum,sumOwnerRows]

theorem exactOwnerModulus (own:X→Bool)(anchor:EnergyRow H F B C K A→X)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ):
    ‖(∏ l∈ownerRows own anchor,Complex.exp (-β*(energyValue D w selected cur mean l:ℂ)))‖=
      Real.exp (-β.re*ownerEnergy own anchor D w selected cur mean):=by
  rw [exactOwnerProduct,Complex.norm_exp]
  simp [Complex.mul_re]

/-- The actual raw/affine/mean owner is evaluated once. The real
numerical owner lower bound from true six-row and annular seed sharing
can immediately receive a separate supremum bound for the non-measure
factors. No positivity or independent normalization is asserted for β. -/
theorem ownerProductSc (own:X→Bool)(anchor:EnergyRow H F B C K A→X)
    (D:H→Rows F B C K)(w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)
    (β Sc:ℂ)(Λ E:ℝ)(hβ:0≤β.re)(hSc:‖Sc‖≤Real.exp Λ)
    (hEnergy:E≤ownerEnergy own anchor D w selected cur mean):
    ‖Sc*(∏ l∈ownerRows own anchor,Complex.exp (-β*(energyValue D w selected cur mean l:ℂ)))‖≤
       Real.exp (Λ-β.re*E):=by
  rw [Complex.norm_mul,exactOwnerModulus,sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul hSc (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hEnergy hβ]))
    (Real.exp_nonneg _) (Real.exp_nonneg _)

end
end XuGap.ActualOwnerEnergyExponential851
#print axioms XuGap.ActualOwnerEnergyExponential851.sumOwnerRows
#print axioms XuGap.ActualOwnerEnergyExponential851.exactOwnerProduct
#print axioms XuGap.ActualOwnerEnergyExponential851.exactOwnerModulus
#print axioms XuGap.ActualOwnerEnergyExponential851.ownerProductSc
