import ChargeLimit.RelativeRatio

/-! Holomorphic dependence of the relative determinant throughout the perturbation region. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Relative

open Matrix
open Propagator (Free Clean green flat)
open Schatten (hs)
variable {N : ℕ+} {cut : Lattice N} {A B C D E F X Y : FieldOp N} {a b c : ℝ}

variable {r : Icc (0:ℝ) 1}

open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

lemma series {A : FieldOp N} (h : ‖A‖ < 1) :
    DifferentiableAt ℂ (fun B : FieldOp N => ∑' k, SignScalar.c k • B^k) A := by
  let p := FormalMultilinearSeries.ofScalars (FieldOp N) (fun k => (SignScalar.c k : ℂ))
  have hr : (1:ENNReal) ≤ p.radius := by
    have ht := p.le_radius_of_bound (r:=1) 1 fun k => by
      rw [FormalMultilinearSeries.ofScalars_norm]
      simpa using SignScalar.c_norm k
    simpa using ht
  have ha : AnalyticAt ℂ p.sum A := by
    apply (p.hasFPowerSeriesOnBall (one_pos.trans_le hr)).analyticOnNhd
    rw [Metric.mem_eball,edist_zero_right,← ofReal_norm]
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_one.mpr h) hr
  have he : p.sum = fun B : FieldOp N => ∑' k, (SignScalar.c k : ℂ) • B^k :=
    FormalMultilinearSeries.ofScalarsSum_eq_tsum _
  rw [he] at ha
  simpa only [Complex.coe_smul] using ha.differentiableAt

lemma complex_dirac (h : ‖slack A‖ < 1) :
    DifferentiableAt ℂ (dirac (N:=N)) A := by
  have hb : DifferentiableAt ℂ (slack (n:=Component N)) A := by
    unfold slack
    fun_prop
  have he : DifferentiableAt ℂ (rsEval (n:=Component N)) A := (series h).comp A hb
  unfold dirac polarity
  fun_prop

lemma complex_matrix (cut : Lattice N) : Differentiable ℂ
    (fun A : FieldOp N => Matrix.det (A * green cut)) := by
  simp_rw [Matrix.det_apply']
  fun_prop

theorem analytic (h : Bound cut (A-core cut) width) :
    DifferentiableAt ℂ (ratio cut) A := by
  let s : Icc (0:ℝ) 1 := ⟨1,by simp⟩
  have he : Bound cut (A-core cut) (s.val/1024) := h.mono (by norm_num [width,s])
  have hh := (contract (Propagator.wilson_free cut) (Tail.safe cut trivial_regular)
    he).actual.trans_lt Tail.rate_lt
  exact (complex_matrix cut _).comp A (complex_dirac hh)

end ChargeLimit.Relative
