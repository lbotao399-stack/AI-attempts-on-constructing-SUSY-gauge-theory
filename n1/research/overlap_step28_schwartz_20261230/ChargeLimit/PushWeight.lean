import ChargeLimit.PushAction

/-! The fine density derivative is inserted once, under the fiber integral.
For an arbitrary mark the derivative of the mark itself is a separate term. -/

noncomputable section
open Paper MeasureTheory Filter Set Module
open scoped Topology
namespace ChargeLimit.Push
open Equation
variable {N : ℕ+} {r : Bool} {e : Edge N} {a : Fin 3}

variable (r : Bool) (cut : Lattice N) (w : Weight N) (e : Edge N) (a : Fin 3)
variable {O A : Mark N} {V : GaugeField N}

def hit (O : Mark N) (U : GaugeField (N*2)) : Grassmann N :=
  slopeWeight r w e a U • O U

def D (O : Mark N) := mean (hit r w e a O)

variable {w} (hw : Smooth fun U => (w.density U : ℂ))

include hw in
lemma hit_tame (h : Tame O) : Tame (hit r w e a O) :=
  h.smul (weight_cont r e a hw).measurable (continuous_bounded (weight_cont r e a hw))

include hw in
lemma hit_slope (h : Smooth O) (U : GaugeField (N*2)) :
    Slope (fun t => weight w O (flow r e a t U))
      (hit r w e a O U + weight w (markDiff r e a O) U) := by
  have g : Slope (fun t => O (flow r e a t U)) (markDiff r e a O U) :=
    diff_slope h _ _ _ _
  apply (g.smul (weight_deriv r e a hw U)).eq
  rw [flow_zero]
  rfl

include hw in
theorem product (h : Smooth O) (V : GaugeField N) :
    Slope (fun t => W w O (turn r e a t V))
      (D r w e a O V + W w (markDiff r e a O) V) := by
  have ht : Tame (markDiff r e a O) := diff_tame h _ _ _
  have hh := hit_tame r e a hw h.tame
  have hd := weight_tame w ht
  exact (derivative (weight_tame w h.tame) (hh.add hd)
    (hit_slope r e a hw h) V).eq (mean_add hh hd V)

include hw in
lemma loaded_point (O : Mark N) (U : GaugeField (N*2)) :
    loaded r cut w e a O U = G cut (fermionLinks U) *
      (hit r w e a O U + weight w O U * K r cut e a (fermionLinks U)) := by
  rw [loaded,raw,weight,Equation.force,mul_add,mul_smul_comm,mul_one,
    mul_add,mul_smul_comm,smul_add,smul_smul,undivided r e a hw]
  simp only [hit,weight,G,K,Equation.kernel,pairForm,mul_add,mul_smul_comm,smul_mul_assoc]

include hw in
theorem differentiated_action (h : Tame O) (V : GaugeField N) :
    P r cut w e a O V =
      G cut V * (D r w e a O V + W w O V * K r cut e a V) := by
  let L := LinearMap.mulRight ℂ (K r cut e a V)
  have hd := hit_tame r e a hw h
  have hk := (weight_tame w h).map L
  have hp := loaded_tame r cut e a hw h
  have k := pull (hd.add hk) hp V (LinearMap.mulLeft ℂ (G cut V)) (by
    intro U hu
    rw [loaded_point r cut e a hw O,hu]
    rfl)
  rw [mean_add hd hk,mean_map (weight_tame w h)] at k
  exact k

end ChargeLimit.Push
