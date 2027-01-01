import ChargeLimit.TonePhase

/-! The longitudinal profiles are literal gradients of real single-color site functions. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}
open Screening (part primitive)

def potential (cut : Lattice N) (i : Fin 4) (s : Bool) : Fluctuation.SiteColour N :=
  fun a x => if a = 2 then -part s (primitive cut i x) else 0

lemma difference (n : 1 < N.val) (cut : Lattice N) (i : Fin 4) (s : Bool) :
    probe i (shape cut i s) = Fluctuation.gradient (potential cut i s) := by
  funext a j x
  simp only [probe,Fluctuation.gradient,Whitney.grad,Whitney.diff,potential]
  by_cases ha : a = 2
  · have h := Screening.primitive_step n cut x i j
    simp only [ha,true_and,if_true,neg_sub_neg]
    cases s <;> simp only [part,shape,Screening.cosSite,Screening.sinSite,
      Bool.false_eq_true,if_false,if_true,← Complex.sub_re,← Complex.sub_im,h] <;>
      split_ifs <;> rfl
  simp [ha]

lemma longitudinal (hc : IsCutoff c) (n : 1 < N.val) (cut : Lattice N)
    (i : Fin 4) (s : Bool) (A : Tree.Links N) :
    gaugeForm c N A (probe i (shape cut i s)) = 0 := by
  rw [difference n]
  exact (Fluctuation.gradients hc _ _).1

end ChargeLimit.GaugeWave
