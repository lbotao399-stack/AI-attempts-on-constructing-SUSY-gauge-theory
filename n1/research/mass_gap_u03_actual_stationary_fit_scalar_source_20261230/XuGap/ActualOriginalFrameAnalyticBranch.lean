import XuGap.ActualOriginalFramePicardBall
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Prod
namespace XuGap
noncomputable section
open Set Filter Function Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
/-- Actual original scaled frame contraction along any admitted
complex one-parameter link direction. Joint primitive analytic map
is the actual x−F(x,A) (or scalar recenter / mean gradient).
The analytic branch and its uniform Picard convergence are produced,
not assumed as an independent minimizing solution. -/
theorem actualOriginalFrameAnalyticBranch (T : ℂ × E → E) (U : Set ℂ)
    (hU : IsOpen U) (r : ℝ) (hr : 0 ≤ r)
    (hT : DifferentiableOn ℂ T (U ×ˢ Metric.closedBall (0:E) r))
    (h0 : ∀ z∈U, ‖T (z,0)‖ ≤ r/4)
    (hLip : ∀ z∈U, ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖T (z,x)-T (z,y)‖ ≤ (1/4:ℝ)*‖x-y‖) :
    ∃ f : ℂ → E, DifferentiableOn ℂ f U ∧
      (∀ z∈U, ‖f z‖≤r/3 ∧ T (z,f z)=f z) ∧
      TendstoUniformlyOn (fun n z => ((fun x => T (z,x))^[n]) 0) f atTop U := by
  classical
  have hEx (z:ℂ)(hz:z∈U) : ∃ x : E, ‖x‖≤r/3 ∧ T (z,x)=x := by
    obtain ⟨x,hx,hfix,_,_⟩ := actualOriginalFramePicardBall (fun x=>T (z,x)) r hr (h0 z hz) (hLip z hz)
    exact ⟨x,hx,hfix⟩
  let f : ℂ→E := fun z=>if hz:z∈U then Classical.choose (hEx z hz) else 0
  have hf (z:ℂ)(hz:z∈U):‖f z‖≤r/3 ∧ T (z,f z)=f z := by
    dsimp [f]
    rw [dif_pos hz]
    exact Classical.choose_spec (hEx z hz)
  let it (n:ℕ)(z:ℂ):E:=((fun x=>T (z,x))^[n]) 0
  have hs (n:ℕ)(z:ℂ):it (n+1) z=T (z,it n z):=Function.iterate_succ_apply' (fun x => T (z,x)) n 0
  have hIt : ∀ n z, z∈U → ‖it n z‖≤r := by
    intro n z hz
    induction n with
    | zero => simpa [it] using hr
    | succ n ih =>
        rw [hs]
        have hh:=hLip z hz (it n z) 0 ih (by simpa using hr)
        rw [sub_zero] at hh
        have hsum:=norm_add_le (T (z,it n z)-T (z,0)) (T (z,0))
        rw [sub_add_cancel] at hsum
        linarith only [hh,hsum,h0 z hz,ih,hr]
  have hErr : ∀ n z, z∈U → ‖f z-it n z‖≤r*(1/4:ℝ)^n := by
    intro n z hz
    have hfr:‖f z‖≤r:=by linarith [ (hf z hz).1,hr]
    induction n with
    | zero => simpa [it] using hfr
    | succ n ih =>
        rw [hs,pow_succ,←(hf z hz).2]
        have h := hLip z hz (T (z,f z)) (it n z) (by rw [(hf z hz).2];exact hfr) (hIt n z hz)
        rw [(hf z hz).2] at h
        nlinarith only [h,ih]
  have hUni : TendstoUniformlyOn it f atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh:Tendsto (fun n:ℕ=>r*(1/4:ℝ)^n) atTop (𝓝 0):=by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num :0≤(1/4:ℝ)) (by norm_num))
    filter_upwards [hh.eventually (gt_mem_nhds hε)] with n hn z hz
    exact lt_of_le_of_lt (by simpa only [dist_eq_norm] using hErr n z hz) hn
  have hDiff:∀ n, DifferentiableOn ℂ (it n) U := by
    intro n
    induction n with
    | zero => simp [it]
    | succ n ih =>
        have hpair := differentiableOn_id.prodMk ih
        have hmap : MapsTo (fun z:ℂ=>(z,it n z)) U (U ×ˢ Metric.closedBall (0:E) r) := by
          intro z hz
          exact ⟨hz,by simpa [Metric.mem_closedBall,dist_eq_norm] using hIt n z hz⟩
        have hh:=hT.comp hpair hmap
        convert hh using 1
        ext z
        exact hs n z
  exact ⟨f,hUni.tendstoLocallyUniformlyOn.differentiableOn (Filter.Eventually.of_forall hDiff) hU,hf,hUni⟩
#print axioms actualOriginalFrameAnalyticBranch
end
end XuGap
