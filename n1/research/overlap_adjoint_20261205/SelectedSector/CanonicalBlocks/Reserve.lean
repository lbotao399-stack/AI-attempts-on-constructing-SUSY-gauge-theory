import CanonicalBlocks.Half
import CanonicalBlocks.Family

/-! The incoming weight is preserved exactly in the rough estimate. Marking any fixed number of incoming positions uses only part of the strict half gain. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths
variable {F T : Type} [DecidableEq F] (x : Raw F T)

variable {h r : ℝ}

omit [DecidableEq F] in
theorem Raw.rough (hh : 0 ≤ h) (hr : 0 ≤ r) (small : r ≤ 1/2) (n : ℕ) :
    (1+(x.pre.length:ℝ))^n * x.cost h r ≤
      h^x.pre.length * (max 1 (Real.sqrt ((h*r)^2+1/2)))^x.raw.length *
      (4^n * (n.factorial:ℝ) * Real.exp (1/4) * Real.exp (-((x.pre.length:ℝ)/4))) := by
  have d := degree_moment hr small x.pre.length n
  have a := mul_le_mul_of_nonneg_left d (by positivity :
    0 ≤ h^x.pre.length * (max 1 (Real.sqrt ((h*r)^2+1/2)))^x.raw.length)
  rw [Raw.cost,mul_pow]
  exact le_trans (le_of_eq (by ring)) a

variable [Fintype F] (site : F → T) (hx : x.valid site)
    {R s B : ℝ} {l : ℕ}

include hx in
theorem Raw.marked (j : ℕ) (q : ℝ) (hh : 0 ≤ h) (pr : 0 < R)
    (hs : 0 ≤ s) (hb : 0 ≤ B) (link : R^2 = l)
    (large : 4 * (RetainedPaths.widthCost s q 1 B)^2 < (l:ℝ)^3) :
    let r := RetainedPaths.widthCost s q 1 B / R^3
    (1+(x.pre.length:ℝ))^j * (∑ i, ‖x.factor h i‖ * r^(x.kept i).length) ≤
      h^x.pre.length * (max 1 (Real.sqrt ((h*r)^2+1/2)))^x.raw.length *
      (4^j * (j.factorial:ℝ) * Real.exp (1/4) * Real.exp (-((x.pre.length:ℝ)/4))) := by
  intro r
  have nn := OccupiedCover.width_nn pr hs hb q
  exact (mul_le_mul_of_nonneg_left (x.bound site hx hh nn) (by positivity)).trans
    (x.rough hh nn ((half_iff pr link hs hb q).mpr large).le j)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.rough
#print axioms XuGap.CanonicalBlocks.Raw.marked
