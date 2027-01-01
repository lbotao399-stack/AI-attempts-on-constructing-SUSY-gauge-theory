import TargetScheduleSuffix.Register

/-! The lowest schedule becomes weakly coupled. A lower bound for the one-loop sum suffices. No massless vacuum ratio, selected parameter or holomorphy on a large period disk is used. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
open TargetReconstruction.Energy
attribute [local instance] History.ng History.space History.conj

variable {n : ℕ} (A : History n)

theorem lower {t : ℝ} (h : domain A t) :
    (center A (Fin.last n)).re - A.r n / 4 + t ≤ (terminal A t).re := by
  have r : cost A (Fin.last n) ≤ (A.r n - A.r 0) / 4 := A.price.step (Fin.last n)
  unfold terminal
  linarith [(band A h (Fin.last n)).1,A.price.pos 0]

theorem comparison {v b t : ℝ} (hv : 0 < v) (z : 60 ≤ scale v)
    (r : A.r n = radius v) (loc : v / 2 - b ≤ (center A (Fin.last n)).re)
    (h : domain A t) : v / 4 - b + t ≤ (terminal A t).re := by
  have e := lower A h
  rw [r] at e
  linarith [radius_small z hv]

variable {P : Schedules} (H : Registered P)

def rising : Prop :=
  ∀ i, ∃ (v : ℕ → ℝ) (b : ℝ), Tendsto v atTop atTop ∧
    ∀ᶠ N in atTop, (H.run 0 i N).r N = radius (v N) ∧
      v N / 2 - b ≤ (center (H.run 0 i N) (Fin.last N)).re

theorem weak (lo : 0 ≤ P.lo) (r : rising H) (i : ℕ) (δ : ℝ) (hd : δ ∈ Icc P.lo P.hi) :
    Tendsto (fun N => (P.b 0 i N δ).re) atTop atTop := by
  obtain ⟨v,b,t,k⟩ := r i
  apply tendsto_atTop.mpr
  intro w
  filter_upwards [k,t.eventually (eventually_gt_atTop 0),
    (scale_top.comp t).eventually (eventually_ge_atTop 60),
    t.eventually (eventually_ge_atTop (4*(w+b-δ+2*H.κ)))] with N e a z y
  have f := comparison _ a z e.1 e.2 (read_domain H lo hd 0 i N)
  rw [H.io 0 i N δ hd]
  linarith

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.lower
#print axioms TargetScheduleSuffix.comparison
#print axioms TargetScheduleSuffix.rising
#print axioms TargetScheduleSuffix.weak
