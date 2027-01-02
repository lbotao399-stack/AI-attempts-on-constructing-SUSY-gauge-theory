import ActualOldNativeCanonicalCoreOwnerBankDefinitions432
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualNativeInverseShell851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I]
/-- The actual native weight price uses exp of a nonnegative physical
distance on the same original column roster. Thus two absolute weighted
Gram prices pay the unweighted difference in each direction. No
additional comparison or window cardinal factor. -/
theorem actualOldNativeAncillaryWeightedDifference432
    (d:I→I→ℝ)(ρ B0 Bf:ℝ)(A Aflat:Matrix I I ℝ)
    (hρ:0≤ρ)(hd:∀i j,0≤d i j)
    (hR:∀i,∑j,(|A i j| * Real.exp (ρ*d i j))≤B0)
    (hC:∀j,∑i,(|A i j| * Real.exp (ρ*d i j))≤B0)
    (hFR:∀i,∑j,(|Aflat i j| * Real.exp (ρ*d i j))≤Bf)
    (hFC:∀j,∑i,(|Aflat i j| * Real.exp (ρ*d i j))≤Bf):
    0≤B0+Bf ∧
      (∀i,∑j,|(A-Aflat) i j|≤B0+Bf) ∧
      (∀j,∑i,|(A-Aflat) i j|≤B0+Bf):=by
  classical
  have hW (M:Matrix I I ℝ)(i j:I):|M i j|≤(|M i j| * Real.exp (ρ*d i j)):=by
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ (hd i j)))
  have hpt (i j:I):|(A-Aflat) i j|≤(|A i j| * Real.exp (ρ*d i j))+(|Aflat i j| * Real.exp (ρ*d i j)):=by
    change |A i j-Aflat i j|≤_
    have habs:|A i j-Aflat i j|≤|A i j|+|Aflat i j|:=by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (A i j) (-Aflat i j)
    exact habs.trans (add_le_add (hW A i j) (hW Aflat i j))
  have r0 i:∑j,|(A-Aflat) i j|≤B0+Bf:=by
    calc
      _≤∑j, ((|A i j| * Real.exp (ρ*d i j))+(|Aflat i j| * Real.exp (ρ*d i j))):=
        Finset.sum_le_sum (fun j _=>hpt i j)
      _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add (hR i) (hFR i)
  have c0 j:∑i,|(A-Aflat) i j|≤B0+Bf:=by
    calc
      _≤∑i, ((|A i j| * Real.exp (ρ*d i j))+(|Aflat i j| * Real.exp (ρ*d i j))):=
        Finset.sum_le_sum (fun i _=>hpt i j)
      _≤_:=by rw [Finset.sum_add_distrib]; exact add_le_add (hC j) (hFC j)
  refine ⟨?_,r0,c0⟩
  obtain ⟨i⟩:= (inferInstance : Nonempty I)
  exact (Finset.sum_nonneg (fun _ _=>abs_nonneg _)).trans (r0 i)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAncillaryWeightedDifference432
