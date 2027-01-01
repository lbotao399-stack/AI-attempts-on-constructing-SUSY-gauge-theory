import TargetScheduleSuffix.Estimates
import TargetScheduleSuffix.Grid

/-! A literal instance of the schedule estimates using the same vacuum normalizer, history and terminal lattice for both spins. The uniform bounds on the two uncompensated functions retain that scalar. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj
open TargetReconstruction Paper Paper.Step14DependentScalarRead

variable (G : Grid) (T : Fits G) (V : Functions G.c)

def cap (M : ℝ) : Prop :=
  ∀ l i N, ∀ z ∈ Metric.ball (0 : ℂ) G.R,
    let A := T.run l i N
    let b := bareCurve A T.κ z
    let v := M * (G.p i / G.p 0)^4 + (scalarCurve A z).re
    ‖V.A (G.n l i N) b‖ ≤ Real.exp v ∧ ‖V.P (G.n l i N) b‖ ≤ Real.exp v

theorem cap_iff (M : ℝ) :
    cap G T V M ↔ ∀ l i N, ∀ z ∈ Metric.ball (0 : ℂ) (family G T V).R,
      ‖(family G T V).F l i N z‖ ≤ Real.exp (M * (family G T V).family.V i) ∧
      ‖(family G T V).FP l i N z‖ ≤ Real.exp (M * (family G T V).family.V i) := by
  unfold cap
  apply forall_congr'
  intro l
  refine forall_congr' fun i => forall_congr' fun N => forall_congr' fun z => ?_
  exact forall_congr' fun _ => and_congr (compensated_norm _ _ _ _ _).symm
    (compensated_norm _ _ _ _ _).symm

theorem assemble (sa : ∀ l i N, ScalarSource (T.run l i N).localStep)
    (ha : ∀ n, Differentiable ℂ (V.A n)) (hp : ∀ n, Differentiable ℂ (V.P n))
    (co : Common (family G T V) (registered G T V))
    (growth : rising (registered G T V) ∨ terminalMesh (registered G T V))
    (size : ∃ M : ℝ, cap G T V M)
    (twist : ∀ l i, ∀ δ ∈ Icc (family G T V).lo (family G T V).hi, ∀ ε > 0, ∀ᶠ N in atTop, ((family G T V).FP l i N δ).re ≤ ((family G T V).F l i N δ).re + ε)
    (floor : ∃ A : ℝ, ∀ l i, ∀ᶠ N in atTop, ∃ y ∈ Icc (family G T V).lo (family G T V).hi, Real.exp (-(A * (family G T V).family.V (i * (family G T V).k))) ≤ ((family G T V).FP l (i * (family G T V).k) N y).re)
    (sign : ∀ l, ∀ K : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ δ ∈ Ioo (family G T V).lo (family G T V).hi, ∀ c, StrictMono c → ∀ H r e, ((family G T V).family.slice l).At δ i c H r e → H ≤ K → -e ≤ ε) :
    (family G T V).Estimates := by
  refine supply _ co growth G.positive G.left G.right G.width G.space ?_ twist floor sign
  obtain ⟨M,m⟩ := size
  exact ⟨M,fun l i N =>
    ⟨compensated_hol _ _ _ (ha _) (sa l i N) (T.small l i N),
      compensated_hol _ _ _ (hp _) (sa l i N) (T.small l i N),
      (cap_iff G T V M).mp m l i N⟩⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.cap
#print axioms TargetScheduleSuffix.cap_iff
#print axioms TargetScheduleSuffix.assemble
