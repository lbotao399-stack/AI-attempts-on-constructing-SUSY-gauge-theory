import TargetScheduleSuffix.Weak

/-! The two one-loop sums on the reference grid leave coefficient 9/11. Even a one-sided error bound works and may depend on the period for this conclusion. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj

def departure {n : ℕ} (A : History n) : ℝ := (extra n A).re

theorem read_departure {n : ℕ} (A : History n) :
    (center A (Fin.last n)).re = A.x + departure A := by
  simp [departure,center,centers,extra,sub_eq_add_neg]

theorem one_loop {n : ℕ} (A : History n) {x m b : ℝ}
    (base : A.x = x) (h : 0 ≤ x) (mesh : 1 < m)
    (drift' : total m - b ≤ departure A) :
    (x + gauge m) / 2 - b ≤ (center A (Fin.last n)).re := by
  rw [read_departure,base]
  rw [total_eq] at drift'
  linarith [gauge_pos mesh]

theorem growth {M : ℕ → ℝ} (m : Tendsto M atTop atTop) (x : ℝ) :
    Tendsto (fun n => x + gauge (M n)) atTop atTop := by
  exact (tendsto_const_nhds (x:=x)).add_atTop
    ((Real.tendsto_log_atTop.comp m).const_mul_atTop (by positivity))

variable {P : Schedules} (H : Registered P)

def loopInput : Prop :=
  ∀ i, ∃ (M : ℕ → ℝ) (b x : ℝ), 0 ≤ x ∧ Tendsto M atTop atTop ∧
    ∀ᶠ N in atTop, (H.run 0 i N).x = x ∧ (H.run 0 i N).r N = radius (x + gauge (M N)) ∧
      total (M N) - b ≤ departure (H.run 0 i N)

theorem rise_of_loop (h : loopInput H) : rising H := by
  intro i
  obtain ⟨M,b,x,hx,m,r⟩ := h i
  refine ⟨_,b,growth m x,?_⟩
  filter_upwards [r,m.eventually (eventually_gt_atTop 1)] with N v e
  exact ⟨v.2.1,one_loop _ v.1 hx e v.2.2⟩

theorem weak_of_loop (lo : 0 ≤ P.lo) (h : loopInput H) :
    ∀ i, ∀ δ ∈ Icc P.lo P.hi, Tendsto (fun N => (P.b 0 i N δ).re) atTop atTop :=
  weak H lo (rise_of_loop H h)

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.departure
#print axioms TargetScheduleSuffix.read_departure
#print axioms TargetScheduleSuffix.one_loop
#print axioms TargetScheduleSuffix.growth
#print axioms TargetScheduleSuffix.loopInput
#print axioms TargetScheduleSuffix.rise_of_loop
#print axioms TargetScheduleSuffix.weak_of_loop
