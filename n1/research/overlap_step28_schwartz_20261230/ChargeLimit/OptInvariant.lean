import ChargeLimit.OptTurn

/-! Invariance of the complete response and its separate form correction, pointwise before integration. -/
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

lemma coarse_anchored (h : Forest.Anchored t) (R : GaugeField (N*2)) :
    fermionLinks (gaugeTransform t R) = fermionLinks R := h.keep R

theorem clover_anchored (h : Forest.Anchored t) (x : Lattice N) (R : GaugeField (N*2)) :
    Clover.strength (gaugeTransform t R) x = Clover.strength R x := by
  funext i j a
  simp only [Clover.strength,Clover.curvature,Clover.loop_gauge,h x,one_mul,inv_one,mul_one]

theorem link_anchored (h : Forest.Anchored t) (hc : IsCutoff c)
    (x : Lattice N) (α : Fin 4) (R : GaugeField (N*2)) :
    Equation.linkRow β hc x α (gaugeTransform t R) = Equation.linkRow β hc x α R := by
  simp only [Equation.linkRow,Equation.average,Equation.source,Equation.force,Equation.kernel,
    score_anchored h,coarse_anchored h]

theorem correction_anchored (h : Forest.Anchored t)
    (x : Lattice N) (α : Fin 4) (R : GaugeField (N*2)) :
    Adapter.correction x α (gaugeTransform t R) = Adapter.correction x α R := by
  simp only [Adapter.correction,Equation.average,Adapter.quadratic,Equation.kernel,coarse_anchored h]

theorem spin_anchored (h : Forest.Anchored t)
    (x : Lattice N) (α : Fin 4) (R : GaugeField (N*2)) :
    Equation.spinRow β x α (gaugeTransform t R) = Equation.spinRow β x α R := by
  simp only [Equation.spinRow,Equation.shift,pairForm,clover_anchored h,coarse_anchored h]

theorem response_anchored (h : Forest.Anchored t) (hc : IsCutoff c) (v w : ℂ)
    (x : Lattice N) (α : Fin 4) (R : GaugeField (N*2)) :
    Equation.response v w β hc x α (gaugeTransform t R) = Equation.response v w β hc x α R := by
  simp only [Equation.response,Equation.mix,link_anchored h,spin_anchored h]

theorem same (hc : IsCutoff c) (v w : ℂ) (x : Lattice N) (α : Fin 4)
    (R : GaugeField (N*2)) :
    Tree.response β hc v w x α (Forest.reduce R) = Tree.response β hc v w x α R := by
  have he : Forest.reduce R = gaugeTransform (Forest.lift R) R := rfl
  rw [Tree.response,Tree.response,he,response_anchored (Forest.anchor R),
    correction_anchored (Forest.anchor R)]

end ChargeLimit.Optimum
