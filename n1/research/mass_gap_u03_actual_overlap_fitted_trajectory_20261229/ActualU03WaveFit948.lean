import Mathlib

/-! Actual overlap step wave normalization is a fixed scalar on
irreducible adjoint (one real coordinate), with extracted stencil
−z and the original remainder W(z). No independent bare wave. -/
noncomputable section
namespace XuGap.ActualU03WaveFit948
open Set Function Metric
open scoped NNReal

def waveTest (E:ℂ→ℂ) (z:ℂ):ℂ := E z-z

theorem fitted_wave (E:ℂ→ℂ) (r:ℝ) (hr:0≤r)
    (hE:∀ z∈closedBall (0:ℂ) r,‖E z‖≤r/2)
    (hLip:∀ z∈closedBall (0:ℂ) r,∀ w∈closedBall (0:ℂ) r,
      ‖E z-E w‖≤(1/4:ℝ)*‖z-w‖) :
    ∃! z, z∈closedBall (0:ℂ) r ∧ waveTest E z=0 := by
  let S:=closedBall (0:ℂ) r
  letI : CompleteSpace S:=isClosed_closedBall.completeSpace_coe
  have h0:(0:ℂ)∈S:=by simpa [S]
  letI : Nonempty S:=⟨⟨0,h0⟩⟩
  let f:S→S:=fun z=>⟨E z.val,by
    change dist (E z.val) 0≤r
    rw [dist_zero_right]
    exact (hE z.val z.property).trans (by linarith)⟩
  have hcon:ContractingWith (1/4:ℝ≥0) f := by
    refine ⟨by exact_mod_cast (show (1/4:ℝ)<1 by norm_num),LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (E z.val) (E w.val)≤_ * dist z.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    norm_num
    exact hLip z.val z.property w.val w.property
  let p:=ContractingWith.fixedPoint f hcon
  have hp:f p=p:=hcon.fixedPoint_isFixedPt.eq
  have hp':E p.val=p.val:=congrArg Subtype.val hp
  refine ⟨p.val,⟨p.property,sub_eq_zero.mpr hp'⟩,?_⟩
  intro w hw
  have hfix:IsFixedPt f (⟨w,hw.1⟩:S):=Subtype.ext (sub_eq_zero.mp hw.2)
  exact congrArg Subtype.val (hcon.fixedPoint_unique hfix)

theorem fitted_wave_half (E:ℂ→ℂ) (r:ℝ) (z:ℂ)
    (hE:∀ z∈closedBall (0:ℂ) r,‖E z‖≤r/2)
    (hz:z∈closedBall (0:ℂ) r) (h:waveTest E z=0) : ‖z‖≤r/2 := by
  have he:E z=z:=sub_eq_zero.mp h
  rw [←he]
  exact hE z hz

theorem fitted_wave_real (E:ℂ→ℂ) (r:ℝ) (z:ℂ)
    (hreal:∀ z,E (star z)=star (E z))
    (hunique:∀ w,w∈closedBall (0:ℂ) r→waveTest E w=0→w=z)
    (hz:z∈closedBall (0:ℂ) r) (h:waveTest E z=0) : z.im=0 := by
  have hs:star z∈closedBall (0:ℂ) r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
  have hh:E z=z:=sub_eq_zero.mp h
  have hs':waveTest E (star z)=0:=by unfold waveTest; rw [hreal,hh,sub_self]
  have e:=hunique (star z) hs hs'
  have ei:=congrArg Complex.im e
  change -z.im=z.im at ei
  linarith

end XuGap.ActualU03WaveFit948
end
#print axioms XuGap.ActualU03WaveFit948.fitted_wave
#print axioms XuGap.ActualU03WaveFit948.fitted_wave_half
#print axioms XuGap.ActualU03WaveFit948.fitted_wave_real
