import ChargeLimit.GreenTangent

/-! The pure action is analytic in the ordered coordinates. The actual smooth cutoff preserves arbitrary finite differentiability. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open scoped ContDiff

lemma links_all (m : WithTop ENat) : ContDiff ℝ m (fun v => (link v).val) := by
  have h (i : Fin 3) : ContDiff ℝ m (fun v : Tree.Vec => (Tree.axis i (v i) 1).val) := by
    simp only [Tree.axis,Adapter.old,arc,mul_one]
    have hf : ContDiff ℝ m (fun v : Tree.Vec => (-1/2:ℝ) * v i) := by fun_prop
    exact ((Complex.ofRealCLM.contDiff.comp hf.cos).smul contDiff_const).add
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf.sin)).smul contDiff_const)
  exact ((h 0).mul (h 1)).mul (h 2)

lemma trace_all (m : WithTop ENat) : ContDiff ℝ m trace := by
  have h (i : Fin 4) : ContDiff ℝ m (fun v : Box => (link (v i)).val) :=
    (links_all m).comp (contDiff_apply ℝ _ i)
  exact Tree.realTrace.contDiff.comp (((h 0).mul (h 1)).mul
    ((starL' ℝ).contDiff.comp ((h 2).mul (h 3))))

lemma read_all (p : Face N) (m : WithTop ENat) : ContDiff ℝ m (read p) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => contDiff_apply ℝ ℝ (slot p i,a)

theorem analytic_action (c : SU2 → ℝ) (N : ℕ+) : ContDiff ℝ ω (action (N:=N) c 0) := by
  apply contDiff_iff_contDiffAt.mpr
  intro X
  apply ContDiffAt.sum (f:=fun p X => atom c (window p 0 X))
  intro p _
  simp only [atom,window,zero_mul,sub_zero]
  exact contDiffAt_const.mul (contDiffAt_const.sub (((trace_all ω).comp (read_all p ω)).contDiffAt.div_const 2))

theorem weighted (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) :
    ContDiffAt ℝ ∞ (action c s) X := by
  obtain ⟨K⟩ := Force.collar L.valid
  apply ContDiffAt.sum (f:=fun p X => atom c (window p s X))
  intro p _
  have h := (trace_all ∞).comp (read_all p ∞)
  have hp : K.k (trace (read p X)) ≠ 0 := by
    rw [trace,← K.eq,loop_eq]
    exact (L.positive hs hx p).ne'
  simp only [atom,window,K.eq]
  exact (contDiffAt_const.mul (contDiffAt_const.sub (h.contDiffAt.div_const 2))).sub
    (contDiffAt_const.mul ((K.smooth.comp h).contDiffAt.log hp))

end Bounds

end ChargeLimit.Chart
