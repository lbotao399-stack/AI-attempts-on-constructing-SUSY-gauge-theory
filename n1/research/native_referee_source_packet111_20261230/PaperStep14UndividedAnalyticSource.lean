import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Topology

/-! The actual raw and extracted amplitudes need only agree on the
real admissible fitted family; their holomorphic continuation on the
same fixed-order disk is unique. The result concerns undivided
amplitudes, never division by the potentially zero vacuum. -/
noncomputable section
open Set Filter Topology Metric
namespace Paper.Step14UndividedAnalyticSource

theorem real_interval_identity {f g:ℂ→ℂ} (r:ℝ) (hr:0<r)
    (hf:DifferentiableOn ℂ f (ball 0 r)) (hg:DifferentiableOn ℂ g (ball 0 r))
    (heq:∀ x:ℝ,0<x→x<r→f (x:ℂ)=g (x:ℂ)):
    EqOn f g (ball 0 r):=by
  apply (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_mem_closure
      (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
      (mem_ball_self hr)
  let u (n:ℕ):ℝ:=(r/2)*(1/((n:ℝ)+1))
  have hu:Tendsto u atTop (𝓝 0):=by
    simpa [u] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (r/2)
  have huc:Tendsto (fun n:ℕ=>(u n:ℂ)) atTop (𝓝 (0:ℂ)):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hu
  apply mem_closure_of_tendsto huc
  apply Eventually.of_forall
  intro n
  have hpos:0<u n:=by dsimp [u]; positivity
  have hden:1≤(n:ℝ)+1:=le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hle:1/((n:ℝ)+1)≤1:= (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hlt:u n<r:=by
    calc
      _≤r/2*1:=mul_le_mul_of_nonneg_left hle (by positivity)
      _<r:=by linarith
  exact ⟨heq _ hpos hlt,by simpa using hpos.ne'⟩

/-- Both holomorphic inputs belong to the actual fitted trial family.
This binds its locally computed extensive scalar to its actual
undivided raw amplitude all the way across the same complex disk. -/
theorem undivided_compensated_identity {raw u read:ℂ→ℂ} (r:ℝ) (hr:0<r)
    (hraw:DifferentiableOn ℂ raw (ball 0 r))
    (hu:DifferentiableOn ℂ u (ball 0 r))
    (hread:DifferentiableOn ℂ read (ball 0 r))
    (hreal:∀ x:ℝ,0<x→x<r → raw (x:ℂ)=Complex.exp (u (x:ℂ))*read (x:ℂ)):
    EqOn (fun z=>Complex.exp (-u z)*raw z) read (ball 0 r):=by
  have hc:DifferentiableOn ℂ (fun z=>Complex.exp (-u z)*raw z) (ball 0 r):=
    (Complex.differentiable_exp.differentiableOn.comp hu.neg
      (fun _ _=>mem_univ _)).mul hraw
  apply real_interval_identity r hr hc hread
  intro x hx hx'
  rw [hreal x hx hx',←mul_assoc,←Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

end Paper.Step14UndividedAnalyticSource
#print axioms Paper.Step14UndividedAnalyticSource.real_interval_identity
#print axioms Paper.Step14UndividedAnalyticSource.undivided_compensated_identity
