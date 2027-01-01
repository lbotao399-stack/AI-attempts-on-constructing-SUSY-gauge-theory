import ChargeLimit.OptMaximum
import ChargeLimit.ScoreStripe
import ChargeLimit.CloverGauge

/-! Both distinguished fine-link turns commute with every anchored gauge transformation. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Optimum
open Tree (Mat Vec Tangent Links block kinetic effective)
variable {N : ℕ+} {i j : Fin 4} {x : Lattice N} {l : Filter ℝ}

variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {P : GaugeField N} {R S : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ}

open Equation (Edge spot flow turn score)
variable {t : Paper.Lattice (N*2) → SU2} {r : Bool} {e : Edge N}

theorem flow_anchored (h : Forest.Anchored t) (r : Bool) (e : Edge N) (a : Fin 3) (s : ℝ)
    (R : GaugeField (N*2)) :
    flow r e a s (gaugeTransform t R) = gaugeTransform t (flow r e a s R) := by
  funext d
  unfold flow
  by_cases he : d = spot r e
  · subst d
    cases r with
    | false =>
      change turnLink _ _ _ _ _ = gaugeTransform _ (turnLink _ _ _ _) _
      simp [turnLink,Equation.mirror,gaugeTransform,spot,h e.1,mul_assoc]
    | true =>
      simp [Equation.right,gaugeTransform,spot,← site_twice,h (e.1+unitStep e.2),mul_assoc]
  rw [Equation.untouched he]
  simp only [gaugeTransform,Equation.untouched he]

theorem score_anchored (h : Forest.Anchored t) (w : Weight N) (r : Bool)
    (e : Edge N) (a : Fin 3) (R : GaugeField (N*2)) :
    score r w e a (gaugeTransform t R) = score r w e a R := by
  simp only [score,flow_anchored h,w.invariant]

theorem literal_anchored (h : Forest.Anchored t) (w : Weight N) (β : ℝ)
    (x : Lattice N) (i : Fin 4) (a : Fin 3) (R : GaugeField (N*2)) :
    Adapter.literal β w x i a (gaugeTransform t R) = Adapter.literal β w x i a R := by
  simp only [Adapter.literal,score_anchored h]

theorem ward_anchored (h : Forest.Anchored t) (w : Weight N) (β : ℝ)
    (x : Lattice N) (i : Fin 4) (a : Fin 3) (R : GaugeField (N*2)) :
    Adapter.ward β w x i a (gaugeTransform t R) = Adapter.ward β w x i a R := by
  linarith only [Adapter.coefficient β w x i a (gaugeTransform t R),
    Adapter.coefficient β w x i a R,literal_anchored h w β x i a R]

end ChargeLimit.Optimum
