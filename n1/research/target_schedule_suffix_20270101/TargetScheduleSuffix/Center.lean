import TargetScheduleSuffix.Response

/-! The local prices control each partial sum. The lower and upper bounds keep the actual accumulated error. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)

def cost (j : Fin (n+1)) : ℝ := ∑ i ∈ Finset.range j.val, A.d i

theorem prefix_bound {z : ℂ} (h : domain A z) (s : Fin (n+1)) :
    ‖fit A z s - center A s - z‖ ≤ cost A s := by
  have e : fit A z s - center A s - z =
      ∑ j ∈ Finset.range s.val, discrepancy A.R A.m (fit A z) j := by
    have b := congrFun (fitted A h).2 s
    change _ + _ + _ = _ at b
    exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mpr (b.symm.trans (by abel)))
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have k : j < n := by have := Finset.mem_range.mp hj; omega
  apply (correction_point A.localStep ⟨j,k⟩ (fit A z) ?_).1
  intro i _
  exact ((fitted A h).1 i).trans_lt (by linarith [A.price.pos i.val])

theorem displacement {z : ℂ} (h : domain A z) (s : Fin (n+1)) :
    ‖fit A z s - center A s‖ ≤ ‖z‖ + (A.r s.val - A.r 0) / 4 := by
  have a := norm_add_le (fit A z s - center A s - z) z
  rw [sub_add_cancel] at a
  apply a.trans
  have q := (prefix_bound A h s).trans (A.price.step s)
  linarith

theorem real_error {t : ℝ} (h : domain A t) (s : Fin (n+1)) :
    |(fit A t s).re - (center A s).re - t| ≤ cost A s := by
  simpa only [Complex.sub_re,Complex.ofReal_re] using
    (Complex.abs_re_le_norm _).trans (prefix_bound A h s)

theorem band {t : ℝ} (h : domain A t) (s : Fin (n+1)) :
    (center A s).re - cost A s + t ≤ (fit A t s).re ∧
    (fit A t s).re ≤ (center A s).re + cost A s + t := by
  obtain ⟨a,b⟩ := abs_le.mp (real_error A h s)
  constructor <;> linarith

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.cost
#print axioms TargetScheduleSuffix.prefix_bound
#print axioms TargetScheduleSuffix.displacement
#print axioms TargetScheduleSuffix.real_error
#print axioms TargetScheduleSuffix.band
