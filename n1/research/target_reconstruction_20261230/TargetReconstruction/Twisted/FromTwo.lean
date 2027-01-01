import TargetReconstruction.Statements.AuxiliaryTwist

/-! `Energy.TwistFromTwo`: the finite inequality `AuxiliaryTwist` and the estimate `TwistCompared` give the clause `twist`. Both stay hypotheses. -/

namespace TargetReconstruction.Energy
open Filter Set

theorem twistFromTwo : TwistFromTwo := by
  intro T P A e C l i δ h ε hε
  have ev : ∀ l i, ∀ᶠ N in atTop, Even (P.n l i N).val := by
    intro l; induction l with
    | zero => exact e
    | succ l ih =>
      intro i
      obtain ⟨M, hM⟩ := eventually_atTop.1 (ih (i + P.k))
      refine eventually_atTop.2 ⟨M + P.K, fun N hN => ?_⟩
      have := hM (N - P.K) (by omega)
      rwa [P.same, Nat.sub_add_cancel (by omega)] at this
  obtain ⟨a, p⟩ := C l i δ h
  filter_upwards [ev l i, (Metric.tendsto_nhds.1 a) (ε/2) (by linarith), (Metric.tendsto_nhds.1 p) (ε/2) (by linarith)] with N h1 h2 h3
  rw [Real.dist_eq, sub_zero] at h2 h3
  have t := (le_abs_self _).trans (T (P.n l i N) P.c (A.b l i N δ) (A.heat l i N δ) (A.mass l i N δ) h1 P.cutoff (A.heat_nonneg l i N δ))
  have q := mul_le_mul_of_nonneg_left t (Real.exp_pos (-A.scalar l i N δ)).le
  rw [P.F_eq l i N δ h, P.FP_eq l i N δ h, Complex.ofReal_re, Complex.ofReal_re]
  linarith [(abs_lt.1 h2).1, (abs_lt.1 h3).2]

end TargetReconstruction.Energy
