import ChargeLimit.TraceInverse

/-! The full second logarithmic derivative with both the acceleration and the inverse term. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LogDet

open Matrix
open scoped ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {H G : ℝ → Matrix I I ℝ}
  {A B : Matrix I I ℝ} {t : ℝ}

def Smooth (H : ℝ → Matrix I I ℝ) (t : ℝ) :=
  ∀ i j, ContDiffAt ℝ 2 (fun s => H s i j) t

omit [Fintype I] [DecidableEq I] in
lemma Smooth.has (h : Smooth H t) : Has H (speed H t) t :=
  fun i j => ((h i j).differentiableAt (by norm_num)).hasDerivAt

omit [Fintype I] [DecidableEq I] in
lemma Smooth.second (h : Smooth H t) : Has (speed H) (speed (speed H) t) t := by
  intro i j
  have hd : ContDiffAt ℝ 1 (_root_.deriv (fun s => H s i j)) t :=
    (Chart.one (h i j)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
  exact (hd.differentiableAt one_ne_zero).hasDerivAt

omit [DecidableEq I] in
lemma Smooth.near (h : Smooth H t) : ∀ᶠ s in 𝓝 t, Smooth H s :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually (by norm_num)

def secondTrace (H : ℝ → Matrix I I ℝ) (t : ℝ) :=
  ((H t)⁻¹ * speed (speed H) t - ((H t)⁻¹ * speed H t)^2).trace

theorem jacobi (h : Smooth H t) (hn : (H t).det ≠ 0) :
    iteratedDeriv 2 (fun s => Real.log (H s).det) t = secondTrace H t := by
  have he : _root_.deriv (fun s => Real.log (H s).det) =ᶠ[𝓝 t]
      fun s => ((H s)⁻¹ * speed H s).trace := by
    filter_upwards [h.near,h.has.det.continuousAt.eventually_ne hn] with s hs hv
    exact (hs.has.log hv).deriv
  have hh := ((h.has.inv hn).mul h.second).tr
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq,hh.deriv]
  rw [secondTrace,neg_mul,add_comm,← sub_eq_add_neg,pow_two,mul_assoc]

end ChargeLimit.LogDet
