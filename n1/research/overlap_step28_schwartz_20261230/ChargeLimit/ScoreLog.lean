import ChargeLimit.ScoreSlope
import ChargeLimit.ForceTurn
import ChargeLimit.TreeWeight

/-! Exact local splitting of the gauge-density score on the open set of strictly positive cutoff factors. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

def multiplier (β s : ℝ) := β/2 + _root_.deriv K.k s / K.k s

lemma vary_log (β : ℝ) {s : ℝ} (h : 0 < K.k s) :
    HasDerivAt (logFace K β) (multiplier K β s) s := by
  have hl : HasDerivAt (fun y : ℝ => β/2 * y) (β/2) s := by
    simpa using (hasDerivAt_id' s).const_mul (β/2)
  exact hl.add ((K.d s).log h.ne')

theorem activity (hc : IsCutoff c) (h : ContinuousAt u 0) (hu : active (u 0) c) :
    ∀ᶠ t in 𝓝 0, active (u t) c := by
  refine eventually_all.mpr fun p => ?_
  exact (((Force.cut_cont hc p).tendsto _).comp h.tendsto).eventually (lt_mem_nhds (hu p))

def term (β : ℝ) (r : Bool) (e : Edge N) (a : Fin 3) (p : Force.Face N)
    (U : GaugeField (N*2)) :=
  struck r e a p U * multiplier K β (Force.tr (Force.loop p U))

theorem split_score {U : GaugeField (N*2)} (h : active U c) (β : ℝ)
    (r : Bool) (e : Edge N) (a : Fin 3) :
    Adapter.logSlope r (wilsonFamily N β K.valid) e a U =
      ∑ p ∈ Force.faces N, term K β r e a p U := by
  let V (s : ℝ) := Adapter.legacy r e a s U
  have hv : ContinuousAt V 0 :=
    ((Equation.turn_cont r (spot r e) a U).comp (continuous_const.mul continuous_id)).continuousAt
  have hz : V 0 = U := no_turn _ _ _ _
  have hd (p : Force.Face N) :
      HasDerivAt (fun s => logFace K β (Force.tr (Force.loop p (V s))))
        (term K β r e a p U) 0 := by
    have hp : 0 < K.k (Force.tr (Force.loop p (V 0))) := by rw [← K.eq,hz]; exact h p
    have he := (vary_log K β hp).comp 0 (trace_slope r e a p U)
    rw [hz,mul_comm] at he
    exact he
  exact ((HasDerivAt.fun_sum (u:=Force.faces N) (fun p _ => hd p)).congr_of_eventuallyEq
    (show (fun s => Real.log (wilsonWeight β c (V s))) =ᶠ[𝓝 0]
      (fun s => ∑ p ∈ Force.faces N, logFace K β (Force.tr (Force.loop p (V s)))) from
      (activity K.valid hv (hz.symm ▸ h)).mono (fun _ ht => log_split K β ht))).deriv

end ChargeLimit.Tree
