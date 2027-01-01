import ChargeLimit.AdapterFaces
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Flat incident squares give zero incoming logarithmic derivative on the single-link curve. -/
noncomputable section
open Paper Matrix
open scoped Topology
namespace ChargeLimit.Adapter
open Equation (Edge Mark flow spot turn score coarse)
variable {N : ℕ+} {x : Lattice N} {i : Fin 4} {a : Fin 3}
  {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

open scoped Matrix.Norms.L2Operator
open Force (Face visits incident loop moving tr)
variable {p : Face N} {e : Edge (N*2)}

theorem even_turn (hc : IsCutoff c) (β : ℝ) (r : Bool)
    (h : ∀ p ∈ incident e, loop p U = 1) (a : Fin 3) (t : ℝ) :
    wilsonWeight β c (turn r e a (-t) U) = wilsonWeight β c (turn r e a t U) := by
  obtain ⟨k,_,hk⟩ := hc.smooth
  unfold wilsonWeight
  refine Finset.prod_congr rfl fun p _ => ?_
  split_ifs with hp
  · have he : tr (loop p (turn r e a (-t) U)) = tr (loop p (turn r e a t U)) := by
      by_cases hv : visits p e
      · have hi := Force.hit_iff.mpr ⟨hp,hv⟩
        rw [circle hi (h _ hi),circle hi (h _ hi),Real.cos_neg]
      rw [Force.still hv,Force.still hv]
    unfold tr loop at he
    rw [hk,hk,he]
  rfl

def spike (x : Lattice N) (i : Fin 4) (a : Fin 3) (t : ℝ) : GaugeField (N*2) :=
  flow false (coarse false x i) a t 1

theorem resting (hc : IsCutoff c) (β : ℝ) (x : Lattice N) (i : Fin 4) (a : Fin 3) (t : ℝ) :
    score true (wilsonFamily N β hc) (coarse true x i) a (spike x i a t) = 0 := by
  have h (p : Face N) (hp : p ∈ incident (spot true (coarse true x i))) :
      loop p (spike x i a t) = 1 := by
    rw [spike,flow,Force.still (disjoint x i hp),flat]
  let f (u : ℝ) := Real.log
    (wilsonWeight β c (flow true (coarse true x i) a u (spike x i a t)))
  have he : (fun u => f (-u)) = f :=
    funext fun u => congrArg Real.log (even_turn hc β true h a u)
  have hh := deriv_comp_neg f 0
  rw [he,neg_zero] at hh
  change _root_.deriv f 0 = 0
  linarith only [hh]

end ChargeLimit.Adapter
