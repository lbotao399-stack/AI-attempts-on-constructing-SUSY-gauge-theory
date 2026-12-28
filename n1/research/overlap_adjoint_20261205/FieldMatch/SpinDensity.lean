import SpinBump

/-! # Approximation inside any strictly enlarged band -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

set_option maxHeartbeats 400000
open Metric Compose Matrix UniformGradient
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
open scoped Pointwise
variable {J : JointSpectrum H} {d e : ℝ} {x y : H}
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {f : SpinGrid → ℝ} {c : ℝ → SL2}



theorem spin_dense (unit : ∀ v, T 1 v = v)
    (strong : ∀ v, Continuous (fun h => T h v))
    (hd : 0 < d) (h : d < e)
    (carry : ∀ b, d < b → ∀ᶠ g in 𝓝 (1:SL2), J.cut b (T g x) = T g x) :
    ∃ v : ℕ → H, (∀ i, spinTestVector J T e (v i)) ∧ Tendsto v atTop (𝓝 x) := by
  obtain ⟨b,hb,hb'⟩ := exists_between h
  apply (mem_closure_iff_seq_limit (s := {v | spinTestVector J T e v})).mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  have k : ∀ᶠ g in 𝓝 (1:SL2), ‖T g x - x‖ < ε/2 := by
    apply (show Continuous (fun g => ‖T g x - x‖) from ((strong x).sub continuous_const).norm).continuousAt.eventually
      (gt_mem_nhds _)
    simp only [unit,sub_self,norm_zero]
    exact half_pos hε
  obtain ⟨u,hu,hc,hn,hs,hm⟩ := spin_bump ((carry b hb).and k)
  refine ⟨spinSmear T x u,⟨x,b,u,hd.trans hb,hb',hu,hc,fun g hg => (hs hg).1,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact lt_of_le_of_lt (spin_smear_error strong hu.continuous hc hn hm
    (fun g hg => (hs hg).2.le)) (half_lt_self hε)

def spinProbe (x y : H) : Op H →L[ℂ] ℂ :=
  (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ H y)

omit [CompleteSpace H] in
theorem spinProbe_eval (x y : H) (X : Op H) :
    spinProbe x y X = ⟪x,X y⟫_ℂ := rfl

theorem spin_probe_limit {v : ℕ → H} (hv : Tendsto v atTop (𝓝 (J.cut d x))) (X : Op H) :
    Tendsto (fun i => spinProbe (v i) (v i) X) atTop (𝓝 (equator_eval J x d X)) := by
  rw [edge_eval]
  exact hv.inner (𝕜 := ℂ) ((X.continuous.tendsto _).comp hv)

#print axioms XuGap.EnergyUnits.spin_dense
#print axioms XuGap.EnergyUnits.spinProbe_eval
#print axioms XuGap.EnergyUnits.spin_probe_limit

end EnergyUnits
end XuGap
