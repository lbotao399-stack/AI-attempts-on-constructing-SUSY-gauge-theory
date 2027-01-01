import TargetScheduleSuffix.Inverse

/-! A common tail of one-loop coefficients leaves exactly the sum over the removed prefix. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

def extra (K : ℕ) {m : ℕ} (D : History m) : ℂ := -∑ j ∈ Finset.range K, D.m j

theorem displaced (base : B.x = A.x) (same : ∀ j < n, B.m (K+j) = A.m j)
    (s : Fin (n+1)) : center B (up K s) - center A s = extra K B := by
  have e : ∑ j ∈ Finset.range s.val, B.m (K+j) = ∑ j ∈ Finset.range s.val, A.m j :=
    Finset.sum_congr rfl fun j hj => same j ((Finset.mem_range.mp hj).trans_le (by omega))
  change (B.x : ℂ) - ∑ j ∈ Finset.range (K+s.val), B.m j -
    ((A.x : ℂ) - ∑ j ∈ Finset.range s.val, A.m j) = _
  rw [base,Finset.sum_range_add,e,extra]
  abel

theorem at_start (base : B.x = A.x) : drift A B = (extra K B).re := by
  simp [drift,center,up,centers,base,extra]

theorem front {κ b D : ℝ} (base : B.x = A.x)
    (loop : ‖extra K B - (κ : ℂ)‖ ≤ b)
    (small : toll (n:=n) (K:=K) B ≤ 1)
    (wide : b + 2 ≤ κ) (top : κ + b + 1 ≤ D) :
    offset A B D ∧ ∀ t : ℝ, domain B t → 1 ≤ changeAt A B t - t := by
  have e : |drift A B - κ| ≤ b := by
    rw [at_start A B base]
    simpa only [Complex.sub_re,Complex.ofReal_re] using
      (Complex.abs_re_le_norm _).trans loop
  obtain ⟨u,v⟩ := abs_le.mp e
  refine ⟨⟨by linarith,by linarith⟩,fun t dt => ?_⟩
  linarith [(exact_bounds A B dt).1]

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.extra
#print axioms TargetScheduleSuffix.displaced
#print axioms TargetScheduleSuffix.at_start
#print axioms TargetScheduleSuffix.front
