import ChargeLimit.TraceColumn

/-! Entrywise product, trace and derivative rules for finite real matrices. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open Matrix
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {H G : ℝ → Matrix I I ℝ}
  {A B : Matrix I I ℝ} {t : ℝ}

omit [Fintype I] [DecidableEq I] in
lemma Has.speed_eq (h : Has H A t) : speed H t = A :=
  Matrix.ext fun i j => (h i j).deriv

omit [DecidableEq I] in
lemma Has.mul (h : Has H A t) (g : Has G B t) :
    Has (fun s => H s * G s) (A * G t + H t * B) t := by
  intro i j
  simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (A:=fun k s => H s i k * G s k j)
    (fun k _ => (h i k).mul (g k j))

omit [DecidableEq I] in
lemma Has.tr (h : Has H A t) :
    HasDerivAt (fun s => (H s).trace) A.trace t :=
  HasDerivAt.fun_sum (A:=fun i s => H s i i) (A':=fun i => A i i) (fun i _ => h i i)

omit [Fintype I] [DecidableEq I] in
lemma Has.constant (A : Matrix I I ℝ) (t : ℝ) : Has (fun _ => A) 0 t :=
  fun _ _ => hasDerivAt_const _ _

omit [Fintype I] [DecidableEq I] in
lemma Has.congr (h : Has H A t) (he : G =ᶠ[𝓝 t] H) : Has G A t := by
  intro i j
  apply (h i j).congr_of_eventuallyEq
  filter_upwards [he] with s hs
  rw [hs]

end ChargeLimit.LogDet
