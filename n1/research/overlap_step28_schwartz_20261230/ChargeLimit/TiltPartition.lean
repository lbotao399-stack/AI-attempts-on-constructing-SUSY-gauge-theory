import ChargeLimit.TiltDerivative
import ChargeLimit.TiltLinear
import ChargeLimit.TiltMean

/-! First and second logarithmic derivatives of the partition function in every linear direction. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}
variable {L : Space I →L[ℝ] ℝ} {t a b : ℝ}

theorem tilted_moment (hr : 0 < r) (hd : Potential r V) (hf : Regular r f)
    (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => moment r (tilt V L u) f)
      (moment r (tilt V L t) (fun x => L x * f x)) t := by
  apply compact_derivative (F:=fun u x => density (tilt V L u) x * f x)
    (G:=fun u x => density (tilt V L u) x * (L x * f x))
    hr (closedBall_mem_nhds t zero_lt_one) (isCompact_closedBall t 1)
  · exact fun u _ x hx => ((hd.tilted L u).cont x hx).mul (hf x hx)
  · rintro ⟨u,x⟩ ⟨_,hx⟩
    have hl : ContinuousAt (fun p : ℝ × Space I => L p.2) (u,x) :=
      L.continuous.continuousAt.comp continuousAt_snd
    exact (((((hd.regular x hx).comp continuousAt_snd).sub
      (continuousAt_fst.mul hl)).neg).rexp).mul (hl.mul ((hf x hx).comp continuousAt_snd))
  intro u _ x _
  have hh := ((((hasDerivAt_id' u).mul_const (L x)).const_sub (V x)).neg.exp).mul_const (f x)
  simpa only [density,tilt,one_mul,neg_neg,mul_assoc,Pi.neg_apply] using! hh

theorem tilted_total (hr : 0 < r) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => total r (tilt V L u)) (moment r (tilt V L t) L) t := by
  simpa only [moment,total,mul_one] using
    tilted_moment (f:=fun _ => 1) hr hd (fun _ _ => continuousAt_const) L t

theorem tilted_slope (hr : 0 < r) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => Real.log (total r (tilt V L u))) (mean r (tilt V L t) L) t :=
  (tilted_total hr hd L t).log ((hd.tilted L t).positive hr).ne'

theorem tilted_variance (hr : 0 < r) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun u => mean r (tilt V L u) L) (covariance r (tilt V L t) L L) t := by
  have hp := (hd.tilted L t).positive hr
  have he := (tilted_moment (f:=L) hr hd (fun _ _ => L.continuous.continuousAt) L t).div
    (tilted_total hr hd L t) hp.ne'
  convert! he using 1
  unfold covariance mean
  simp only [Pi.mul_def]
  field_simp


end ChargeLimit.Brascamp.Mesh
