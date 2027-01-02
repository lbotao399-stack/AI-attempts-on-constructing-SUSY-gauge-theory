import GaugeBeam

/-! # Fubini for the contracted marked density

The scalar balance needs only integrability of the input contraction.
It gives no estimate of the norm of the whole outgoing vector. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson NormedSpace MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
private theorem density_integrable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsFiniteMeasure μ] {ν : Measure B} [IsFiniteMeasure ν]
    {p : A × B → ℝ} (hp : Measurable p) (C : ℝ) (hb : ∀ x, ‖p x‖ ≤ C)
    {f : B → ℂ} (hf : Integrable f ν)
    {w : A × B → ℂ} (he : ∀ z, w z = p z • f z.2) :
    Integrable w (μ.prod ν) := by
  have h : Integrable (fun z : A × B => p z • f z.2) (μ.prod ν) :=
    (hf.comp_snd μ).bdd_smul C hp.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  exact h.congr (Filter.Eventually.of_forall fun z => (he z).symm)

private theorem scalar_meas {A B S T : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace S] [MeasurableSpace T] {p : B × A → ℝ} (hp : Measurable p) :
    Measurable (fun z : (A × S) × (B × T) => p (z.2.1,z.1.1)) :=
  hp.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))

private theorem kernel_meas {a b : Side}
    (T : RG.StepData (More a) (More b)) (β : ℝ) (hp : T.IsKernel β SU.group) :
    Measurable (fun z : Orbit a × Orbit b => T.density β z.2.1 z.1.1) :=
  scalar_meas (S:=Ids a) (T:=Ids b) hp.meas

private theorem kernel_bound {a b : Side}
    (T : RG.StepData (More a) (More b)) (β : ℝ) (hp : T.IsKernel β SU.group) :
    ∃ C : ℝ, ∀ z : Orbit a × Orbit b, ‖T.density β z.2.1 z.1.1‖ ≤ C := by
  obtain ⟨C,hC⟩ := hp.bound
  exact ⟨C,fun z => (Real.norm_of_nonneg (hp.positive z.2.1 z.1.1)).le.trans (hC _ _)⟩

variable {N a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}
variable (P : Grasp Y B δ) (G : Ratio (CSide a B) (CSide b B))
variable (T : RG.StepData (More (CSide a B)) (More (CSide b B))) (β : ℝ)
variable (M : Tulip.Male) (Q : Op Slot)
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable (X : ι → Orbit (CSide a B) → Orbit (CSide b B) → nomA a b B)
variable (v : Orbit (CSide b B) → Wave (Single (CSide b B)))
variable (h : G.count = L) (k : P.roundZ ≤ (CSide a B).val)
variable (g : ∀ i s u, JointB G (X i s u) δ) (hd : 0 < δ)
variable (hp : T.IsKernel β SU.group)
variable (hv : Integrable (fun u => contraction (CSide b B) (v u)) (integrationLaw (CSide b B)))
include h k g hd hp hv

theorem contraction_integrable :
    Integrable (fun z : Orbit (CSide a B) × Orbit (CSide b B) =>
        contraction (CSide a B) (transfer G T β M Q X v j z.1 z.2))
      ((integrationLaw (CSide a B)).prod (integrationLaw (CSide b B))) := by
  obtain ⟨C,hC⟩ := kernel_bound T β hp
  exact density_integrable (kernel_meas T β hp) C hC hv (fun z =>
    transfer_contraction P G T β M Q X v h k g hd z.1 z.2)

theorem contracted_integral :
    (∫ s, (∫ u, contraction (CSide a B) (transfer G T β M Q X v j s u)
      ∂integrationLaw (CSide b B)) ∂integrationLaw (CSide a B)) =
      ∫ u, contraction (CSide b B) (v u) ∂integrationLaw (CSide b B) := by
  have hi := contraction_integrable P G T β M Q X v h k g hd hp hv
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  exact integral_congr_ae (Filter.Eventually.of_forall (transfer_mass P G T β M Q X v h k g hd hp))

end
end Paper.Occupied
