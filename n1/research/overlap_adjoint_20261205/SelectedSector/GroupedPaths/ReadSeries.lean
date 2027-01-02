import GroupedPaths.ReadLists

/-! Every power and every tail of the actual Neumann series keeps a finite list per occurrence. No finite bound on the number of paths is used. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {Ω Link Value I J K : Type} {α : ℝ} {U : Ω → Link → Value}

theorem Paths.reads.series [Fintype J] [Fintype K] {A : I → Paths Ω α J K}
    {v : I → ℝ} (hv : Summable v) (h : ∀ k, (A k).both (v k))
    (r : ∀ k, (A k).reads U) : (Paths.series A hv h).reads U :=
  fun i j => Entry.reads.collect (fun k => r k i j) (Paths.series_summable A hv h i j)

theorem Paths.reads.scale {A : Paths Ω α I J} (a : A.reads U) (z : ℂ) :
    (A.scale z).reads U := fun i j => (Entry.reads.constant z).concat (a i j)

variable [Fintype I] [DecidableEq I] {E : Paths Ω α I I}

omit [Fintype I] in
theorem Paths.reads.unit : (Paths.unit : Paths Ω α I I).reads U := by
  intro i j
  by_cases h : i = j
  · simpa only [Paths.unit, if_pos h] using
      (Entry.reads.constant (U := U) (α := α) 1)
  · simpa only [Paths.unit, if_neg h] using (Entry.reads.empty (U := U) (α := α))

theorem Paths.reads.pow (r : E.reads U) (k : ℕ) : (E.power k).reads U := by
  induction k with
  | zero => exact Paths.reads.unit
  | succ k ih => exact r.mul ih

theorem Paths.reads.tail (r : E.reads U) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1)
    (hE : E.both q) (k : ℕ) : (E.remainder hq lt hE k).reads U :=
  Paths.reads.series (A := fun j => E.power (j+k)) (scalar_remainder hq lt k).summable
    (fun j => E.power_both hq hE (j+k)) (fun j => r.pow (j+k))

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.reads.series
#print axioms XuGap.GroupedPaths.Paths.reads.scale
#print axioms XuGap.GroupedPaths.Paths.reads.unit
#print axioms XuGap.GroupedPaths.Paths.reads.pow
#print axioms XuGap.GroupedPaths.Paths.reads.tail
