import ChargeLimit.SlideRegular
import ChargeLimit.TreeHaarGauge

/-! Global color changes preserve the free measure, both weights and the action at the cold background. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable (r : SU2)

def twist (r : SU2) (F : Space N) : Space N :=
  TreeHaar.act (fun _ => r) F

lemma twist_law (N : ℕ+) : MeasurePreserving (twist (N:=N) r) (law (Free N)) (law (Free N)) :=
  TreeHaar.act_law _

def rotate (r : SU2) (U : GaugeField (N*2)) :=
  gaugeTransform (fun _ => r) U

lemma base_twist (F : Space N) : fill 1 (twist r F) = rotate r (fill 1 F) := by
  have h := TreeHaar.commute (fun _ => r) 1 F
  have he : gaugeTransform (fun _ => r) (1 : GaugeField N) = 1 := by
    funext e
    simp [gaugeTransform]
  rw [he] at h
  exact h

lemma weight_twist (hc : IsCutoff c) (F : Space N) :
    prefactor c 1 (twist r F) = prefactor c 1 F := by
  rw [Laplace.prefactor,base_twist]
  exact (wilsonFamily N 0 hc).invariant _ _

lemma action_rotate (U : GaugeField (N*2)) : Force.action (rotate r U) = Force.action U := by
  have h := Forest.gauge_wilson U (fun _ => r)
  rw [Tree.wilson,Tree.wilson] at h
  unfold rotate
  linarith only [h]

lemma heat_twist (β : ℝ) (F : Space N) : heat β (twist r F) = heat β F := by
  rw [heat,heat,Laplace.action,Laplace.action,base_twist,action_rotate]

def Invariant (g : Fields N → ℝ) :=
  ∀ (r : SU2) (U : GaugeField (N*2)), g (point (rotate r U)) = g (point U)

lemma energy_invariant (N : ℕ+) : Invariant (energy (N:=N)) := by
  intro r U
  rw [energy_value,energy_value,action_rotate]

lemma cutoff_invariant (K : Force.Collar c) (N : ℕ+) : Invariant (cutoff (N:=N) K) := by
  intro r U
  rw [cutoff_value,cutoff_value]
  exact (wilsonFamily N 0 K.valid).invariant _ _

end Model

end ChargeLimit.Thermal
