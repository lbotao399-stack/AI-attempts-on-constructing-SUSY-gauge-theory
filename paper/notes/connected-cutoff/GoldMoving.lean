import GoldJoint
import GoldResidual

/-! Joint limits and replacement on raw retained orbits. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson MeasureTheory Filter ConnectedCutoff
open YM.CF.Cube YM.CF.Skye YM.CF.Scree
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section

variable {a : Side} {D M : ℝ}
    {z z' y y' : ℕ → Orbit a → ℂ} {e e' : ℕ → ℂ}
    {H H' F F' : ℕ → C(GaugeField (a*2),ℂ)}
    (h : ∀ᶠ n in atTop, JointReading D (z n) (y n) (e n) (H n) (F n))
    (h' : ∀ᶠ n in atTop, JointReading D (z' n) (y' n) (e' n) (H' n) (F' n))
    (hp : ∀ t : C(GaugeField (a*2),ℂ), Tendsto
      (fun n => ∫ s, (beamProbability (z n) s - beamProbability (z' n) s) * t (readLinks s) ∂city _)
        atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, F n ∈ retainedTests a D M)
    (hg : ∀ᶠ n in atTop, F' n ∈ retainedTests a D M)
include h h' hp

theorem joint_vacuum_tests (t : C(GaugeField (a*2),ℂ)) :
    Tendsto (fun n => ∫ s, (H n (readLinks s) - H' n (readLinks s)) * t (readLinks s) ∂city _)
      atTop (𝓝 0) := by
  refine (hp t).congr' ?_
  filter_upwards [h,h'] with n hn hn'
  simp only [hn.normalized,hn'.normalized]

theorem joint_vacuum_converges :
    Tendsto (fun n => H n - H' n) atTop (𝓝 0) :=
  retained_vacuum_agreement H H' (h.mono fun _ hn => hn.vacuum)
    (h'.mono fun _ hn => hn.vacuum) (joint_vacuum_tests h h' hp)

include hf

theorem joint_residual :
    Tendsto (fun n => (e n - e' n) -
      ∫ s, H' n (readLinks s) * (F n (readLinks s) - F' n (readLinks s)) ∂city _)
        atTop (𝓝 0) := by
  refine (retained_residual H H' F F' (h.mono fun _ hn => hn.vacuum)
    (h'.mono fun _ hn => hn.vacuum) hf (joint_vacuum_tests h h' hp)).congr' ?_
  filter_upwards [h,h'] with n hn hn'
  simp only [hn.value,hn'.value]

theorem joint_conditional_residual :
    Tendsto (fun n => (e n - e' n) -
      ∫ s, beamProbability (z' n) s * (y n s / z n s - y' n s / z' n s) ∂city _)
        atTop (𝓝 0) := by
  refine (joint_residual h h' hp hf).congr' ?_
  filter_upwards [h,h'] with n hn hn'
  simp only [hn'.normalized,hn.test,hn'.test]

include hg

theorem joint_cluster_criterion :
    Tendsto (fun n => e n - e' n) atTop (𝓝 0) ↔
    ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∀ W ∈ retainedVacua a D, ∀ A ∈ retainedTests a D M, ∀ B ∈ retainedTests a D M,
        Tendsto (H' ∘ φ) atTop (𝓝 W) → Tendsto (F ∘ φ) atTop (𝓝 A) →
        Tendsto (F' ∘ φ) atTop (𝓝 B) →
        (∫ s, W (readLinks s) * (A (readLinks s) - B (readLinks s)) ∂city _) = 0 := by
  rw [← retained_residual_criterion H' F F' (h'.mono fun _ hn => hn.vacuum) hf hg]
  have hr := joint_residual h h' hp hf
  constructor
  · intro he
    simpa only [sub_sub_cancel,sub_zero] using he.sub hr
  · intro he
    simpa only [sub_add_cancel,add_zero] using hr.add he

theorem joint_dense_convergence (s : ℕ → Orbit a) (hs : DenseRange (readLinks ∘ s))
    (he : ∀ j, Tendsto (fun n => y n (s j) / z n (s j) - y' n (s j) / z' n (s j))
      atTop (𝓝 0)) :
    Tendsto (fun n => F n - F' n) atTop (𝓝 0) ∧
    Tendsto (fun n => e n - e' n) atTop (𝓝 0) := by
  have hs' : Tendsto (fun n => F n - F' n) atTop (𝓝 0) := by
    refine retained_dense_agreement F F' hf hg _ hs fun j => (he j).congr' ?_
    filter_upwards [h,h'] with n hn hn'
    simp only [Function.comp_apply,hn.test,hn'.test]
  refine ⟨hs',(joint_cluster_criterion h h' hp hf hg).mpr ?_⟩
  intro φ hφ W _ A _ B _ _ ha hb
  have heq : A - B = 0 := tendsto_nhds_unique (ha.sub hb) (hs'.comp hφ.tendsto_atTop)
  simp only [sub_eq_zero.mp heq,sub_self,mul_zero,integral_zero]

end
end Paper.Occupied
