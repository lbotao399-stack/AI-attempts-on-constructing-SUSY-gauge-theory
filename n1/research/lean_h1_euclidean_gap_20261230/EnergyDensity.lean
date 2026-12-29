import NullRapidity
import NullFubini
import OrbitNull

/-!
# Absolute continuity of the nonzero-energy marginal

Apply Fubini before selecting the group element. All the vector
measures are those of the original Lorentz representation.
-/
noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped InnerProductSpace
namespace XuGap

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]

theorem measurable_boost_energy (n : Spatial) :
    Measurable (Function.uncurry (fun (p : FourMomentum) (u : ℝ) => (rapidityMap n u p).1)) := by
  have hl : Measurable (fun z : FourMomentum × ℝ => ⟪z.1.2,n⟫_ℝ) :=
    (continuous_fst.snd.inner continuous_const).measurable
  have hE : Measurable (fun z : FourMomentum × ℝ => z.1.1) := measurable_fst.fst
  exact ((measurable_snd.mul (hE.sub hl)).add ((hE.add hl).div measurable_snd)).div_const 2

variable (A : LorentzAction S L) [SeparableSpace L]

include A in
theorem LorentzAction.energy_null {s : Set ℝ} (hs : MeasurableSet s)
    (h : volume s = 0) (h0 : 0 ∉ s) (x : H) :
    S.μ x (Prod.fst ⁻¹' s) = 0 := by
  let n : Spatial := EuclideanSpace.single 0 (1 : ℝ)
  have hn : ‖n‖ = 1 := by simp [n]
  let μ := fun i => S.μ ((A.motion (denseSeq L i)).W x)
  letI : ∀ i, IsFiniteMeasure (μ i) := fun _ => S.finite _
  obtain ⟨u,hu,all⟩ := select_positive_parameter μ
    (fun p z => (rapidityMap n z p).1)
    (measurable_boost_energy n) hs
    (fun p => rapidity_null (p.1 - ⟪p.2,n⟫_ℝ) (p.1 + ⟪p.2,n⟫_ℝ) h h0)
  obtain ⟨g,hg⟩ := A.boost n hn u hu
  rw [JointSpectrum.event_zero (hs.preimage measurable_fst)]
  refine A.event_orbit (hs.preimage measurable_fst) x g ?_
  rw [hg]
  exact all

def JointSpectrum.energyPart (S : JointSpectrum H) (x : H) : Measure ℝ :=
  ((S.μ x).map Prod.fst).restrict ({0}ᶜ)

theorem JointSpectrum.energy_finite (S : JointSpectrum H) (x : H) :
    IsFiniteMeasure (S.energyPart x) := by
  letI := S.finite x
  unfold energyPart
  infer_instance

include A in
theorem LorentzAction.energy_ac (x : H) : S.energyPart x ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hz => ?_
  rw [JointSpectrum.energyPart, Measure.restrict_apply hs, Measure.map_apply measurable_fst
    (hs.inter (measurableSet_singleton 0).compl)]
  exact A.energy_null (hs.inter (measurableSet_singleton 0).compl)
    (measure_mono_null inter_subset_left hz) (by simp) x

#print axioms XuGap.measurable_boost_energy
#print axioms XuGap.LorentzAction.energy_null
#print axioms XuGap.JointSpectrum.energyPart
#print axioms XuGap.JointSpectrum.energy_finite
#print axioms XuGap.LorentzAction.energy_ac
end XuGap
