import ChargeLimit.PushDerivative

/-! Joint marked action before division, and its two coarse derivatives. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O A : Mark N} {V : GaugeField N}

def W (O : Mark N) := mean (weight w O)

def G (V : GaugeField N) : Grassmann N :=
  gaussianOn (onSpin chargeConj * overlap cut V)

def K (V : GaugeField N) : Grassmann N :=
  form (onSpin chargeConj * dirac r cut V e a)

def F (O : Mark N) := mean (raw cut w O)

def P (O : Mark N) := mean (loaded r cut w e a O)

theorem joint (h : Tame O) (V : GaugeField N) :
    F cut w O V = G cut V * W w O V := by
  refine pull (weight_tame w h) (raw_tame cut w h) V (LinearMap.mulLeft ℂ (G cut V))
    fun U hu => ?_
  simp only [raw,weight,pairForm,hu,LinearMap.mulLeft_apply,G,mul_smul_comm]

theorem move_const (h : Tame O) (V : GaugeField N) (L : Grassmann N →ₗ[ℂ] Grassmann N) :
    W w (fun U => L (O U)) V = L (W w O V) := by
  refine pull (weight_tame w h) (weight_tame w (h.map L)) V L fun U _ => ?_
  rw [weight,weight,map_smul]

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

include hw in
theorem coarse_deriv (h : Smooth O) (V : GaugeField N) :
    Slope (fun t => F cut w O (turn r e a t V))
      (G cut V * W w (markDiff r e a O) V + P r cut w e a O V) := by
  have d := derivative (raw_tame cut w h.tame) (jet_tame r cut e a hw h)
    (raw_slope r cut e a hw h) V
  apply d.eq
  have ht : Tame (markDiff r e a O) := diff_tame h _ _ _
  refine (mean_add (raw_tame cut w ht) (loaded_tame r cut e a hw h.tame) V).trans ?_
  exact congrArg (· + P r cut w e a O V) (joint cut w ht V)

include hw in
theorem pushdown (h : Smooth O) (V : GaugeField N) :
    Slope (fun t => G cut (turn r e a t V) * W w O (turn r e a t V))
      (G cut V * W w (markDiff r e a O) V + P r cut w e a O V) := by
  have d := coarse_deriv r cut e a hw h V
  simp only [joint cut w h.tame] at d
  exact d

end ChargeLimit.Push
