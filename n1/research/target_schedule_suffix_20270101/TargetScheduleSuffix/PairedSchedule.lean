import TargetScheduleSuffix.Register

/-! A common microscopic coupling on the same box for the two actual schedules. The endpoints keep a unit displacement, even when the collar is closed. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj

variable {P : Schedules} (H : Registered P)

structure Common (P : Schedules) (H : Registered P) where
  L : ℝ
  b : ℝ
  ratio : 1 < L
  wide : b + 2 ≤ P.K * total L
  cap : P.K * total L + b + 1 ≤ P.C₁
  room : ∀ l i N, roomFor (H.run l (i+P.k) N).x (P.K * gauge L) P.C₁
  high : ∀ l i N, P.hi ≤ radius (H.run l (i+P.k) N).x / 64
  matchR : ∀ l i N, Relates (H.run l (i+P.k) N) (H.run (l+1) i (P.K+N))
  pair : ∀ l i N, Aligned (H.run l (i+P.k) N) (H.run (l+1) i (P.K+N))
    (P.K * gauge L) (P.K * total L) b

variable (C : Common P H) (lo : 0 ≤ P.lo)
include C lo

theorem same_bare (l i N : ℕ) {δ : ℝ} (h : δ ∈ Icc (P.lo + P.C₁) P.hi) :
    ∃ t ∈ Icc (δ-P.C₁) (δ-1), t ∈ Icc P.lo P.hi ∧
      P.b l (i+P.k) N δ = P.b (l+1) i (N+P.K) t := by
  obtain ⟨t,r,d,_,_,e⟩ := paired (C.matchR l i N) (C.pair l i N)
    (mul_nonneg (Nat.cast_nonneg _) (gauge_pos C.ratio).le)
    C.wide C.cap (C.room l i N) lo (C.high l i N) h
  have a : δ ∈ Icc P.lo P.hi := ⟨by linarith [r.2,d.1],h.2⟩
  refine ⟨t,r,d,?_⟩
  rw [Nat.add_comm N P.K]
  apply Complex.ext
  · rw [H.io _ _ _ _ a,H.io _ _ _ _ d,e]
  · rw [P.bare _ _ _ _ a,P.bare _ _ _ _ d]

theorem actual_shift :
    ∀ l i N, ∀ δ ∈ Icc (P.lo + P.C₁) P.hi, ∃ δ' ∈ Icc (δ - P.C₁) δ,
      (P.b l (i + P.k) N δ).re = (P.b (l + 1) i (N + P.K) δ').re := by
  intro l i N δ h
  obtain ⟨t,a,_,eq⟩ := same_bare H C lo l i N h
  exact ⟨t,⟨a.1,by linarith [a.2]⟩,congrArg Complex.re eq⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.Common
#print axioms TargetScheduleSuffix.same_bare
#print axioms TargetScheduleSuffix.actual_shift
