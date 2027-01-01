import TargetScheduleSuffix.PairedSchedule

/-! Undo the two schedule-specific compensated scalar factors before identifying the two vacuum readings. No nonvanishing premise is needed. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj
open TargetReconstruction Paper

variable {P : Schedules} (H : Registered P) (C : Common P H) (lo : 0 ≤ P.lo)

def undo (P : Schedules) (l i N : ℕ) (δ : ℝ) (w : ℂ) : ℂ :=
    (Real.exp (P.u l i N δ) : ℂ) * w

theorem cancel_exp (w u : ℝ) :
    (Real.exp u : ℂ) * ((Real.exp (-u) * w : ℝ) : ℂ) = (w : ℂ) := by
  rw [← Complex.ofReal_mul,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem undone (P : Schedules) (l i N : ℕ) {δ : ℝ} (h : δ ∈ Icc P.lo P.hi) :
    undo P l i N δ (P.F l i N δ) = partitionA (P.n l i N) P.c (P.b l i N δ).re ∧
    undo P l i N δ (P.FP l i N δ) = partitionP (P.n l i N) P.c (P.b l i N δ).re := by
  rw [P.F_eq l i N _ h,P.FP_eq l i N _ h]
  exact ⟨cancel_exp _ _,cancel_exp _ _⟩

include C lo in
theorem same_partition (l i N : ℕ) {δ : ℝ} (h : δ ∈ Icc (P.lo + P.C₁) P.hi) :
    ∃ t ∈ Icc (δ-P.C₁) (δ-1), t ∈ Icc P.lo P.hi ∧
    P.b l (i+P.k) N δ = P.b (l+1) i (N+P.K) t ∧
    undo P l (i+P.k) N δ (P.F l (i+P.k) N δ) =
      undo P (l+1) i (N+P.K) t (P.F (l+1) i (N+P.K) t) ∧
    undo P l (i+P.k) N δ (P.FP l (i+P.k) N δ) =
      undo P (l+1) i (N+P.K) t (P.FP (l+1) i (N+P.K) t) := by
  obtain ⟨t,ht,dt,e⟩ := same_bare H C lo l i N h
  have a : δ ∈ Icc P.lo P.hi := ⟨by linarith [ht.2,dt.1],h.2⟩
  obtain ⟨u,v⟩ := undone P l (i+P.k) N a
  obtain ⟨y,z⟩ := undone P (l+1) i (N+P.K) dt
  refine ⟨t,ht,dt,e,?_⟩
  rw [u,v,y,z,P.same l i N,e]
  exact ⟨rfl,rfl⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.undo
#print axioms TargetScheduleSuffix.cancel_exp
#print axioms TargetScheduleSuffix.undone
#print axioms TargetScheduleSuffix.same_partition
