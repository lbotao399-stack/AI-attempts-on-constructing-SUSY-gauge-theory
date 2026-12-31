import ChargeLimit.FreeGramAdj

/-! Unreflected free integrals and their exact relation to the smeared Gram matrix. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

def bare (g : Test) : Table := Matrix.of fun a b =>
  ∫ p, Free.weight g p * raw (Born.sep p) a.1 b.1 a.2 b.2

lemma raw_cont (hx : x ≠ 0) (a b : Cube.Input) :
    ContinuousAt (fun y => raw y a.1 b.1 a.2 b.2) x := by
  have hc : ContinuousAt Born.spinLine x :=
    (Born.rad_smooth hx 2).continuousAt.smul Born.slash_smooth.continuous.continuousAt
  exact (Born.tensor_cont hx _ _ _ _).neg.mul
    ((Born.entry b.2 a.2).continuous.continuousAt.comp (hc.mul continuousAt_const))

lemma bare_integrable (hg : Free.Probe g) (a b : Cube.Input) :
    Integrable (fun p => Free.weight g p * raw (Born.sep p) a.1 b.1 a.2 b.2) :=
  Born.integrable_piece hg (fun _ hp => (Free.weight_continuous g).continuousAt.mul
    ((raw_cont (Born.sep_ne hg hp) a b).comp Born.sep.continuous.continuousAt))
    (fun _ hp => by rw [Free.weight_support hp,zero_mul])

theorem recover (hg : Free.Probe g) : adj (bare g) = smear g := by
  ext a b
  simp only [adj,bare,Matrix.of_apply,← integral_div,← integral_const_mul]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [gram,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  intro c _
  exact ((bare_integrable hg (a.1,c) b).div_const _).const_mul _

theorem bare_test (hg : Free.Probe g) (v : Spin) :
    test (bare g) v v = reading g v := by
  rw [← adj_form,recover hg,reading]

end ChargeLimit.FreeGram
