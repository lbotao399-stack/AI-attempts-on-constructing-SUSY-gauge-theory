import ChargeLimit.ScreenJet
import ChargeLimit.ScreenInverse

/-! The complex half-logdet Hessian, retaining the second derivative of the operator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {H : ℝ → Matrix I I ℂ}
  {A B C : Matrix I I ℂ} {t : ℝ}

def pair (G B C : Matrix I I ℂ) :=
  (G * C).trace / 2 - (G * B * (G * B)).trace / 4

lemma jacobi (h : Jet H A B C) (hn : A.det ∈ Complex.slitPlane) :
    deriv (deriv (fun s => Complex.log (H s).det)) 0 = 4 * pair A⁻¹ B C := by
  rw [← h.value] at hn
  have he : deriv (fun s => Complex.log (H s).det) =ᶠ[𝓝 0]
      fun s => ((H s)⁻¹ * deriv H s).trace := by
    filter_upwards [h.near,(det_deriv h.has).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hn)] with s hs hv
    exact (log_deriv hs hv).deriv
  have hh := tr_deriv ((inv_deriv h.has (Complex.slitPlane_ne_zero hn)).fun_mul h.twice)
  rw [he.deriv_eq,hh.deriv,h.first,h.value,neg_mul,mul_assoc (A⁻¹ * B),mul_smul_comm,
    trace_add,trace_neg,trace_smul,Complex.real_smul,Complex.ofReal_ofNat,pair]
  ring

lemma pf_trace {f : ℝ → ℝ} (h : Jet H A B C) (hn : A.det ∈ Complex.slitPlane)
    (hf : ContDiffAt ℝ 2 f 0)
    (he : (fun s => Complex.log (H s).det) =ᶠ[𝓝 0] fun s => 2 * (f s : ℂ)) :
    ((iteratedDeriv 2 f 0 / 2 : ℝ) : ℂ) = pair A⁻¹ B C := by
  have p := jet hf
  have hd : deriv (fun s => Complex.log (H s).det) =ᶠ[𝓝 0]
      (fun s => 2 * (↑(deriv f s) : ℂ)) := by
    filter_upwards [he.deriv,p.near] with s hs h'
    exact hs.trans (h'.ofReal_comp.const_mul 2).deriv
  have eq := jacobi h hn
  have h2 := p.twice
  rw [← p.second] at h2
  rw [hd.deriv_eq,(h2.ofReal_comp.const_mul 2).deriv] at eq
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,
    Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination eq / 4

end ChargeLimit.Screening
