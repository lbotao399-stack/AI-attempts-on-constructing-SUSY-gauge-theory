import D4Bridge.SpinContinuity
import XuGap.RotationChoice
import XuGap.VacuumContinuity

/-! The orbit of every physical four-momentum is continuous. Apply
the original rotation selection at the pole without choosing a global
continuous spin section. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate
variable {H Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Group Λ] [TopologicalSpace Λ] [MeasurableSpace Λ]
    {J : JointSpectrum H} {A : LorentzAction J Λ} (B : SpinKinematics A)
    [IsTopologicalGroup Λ] [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]

omit [BorelSpace Λ] [LocallyCompactSpace Λ] [SecondCountableTopology Λ]
    [IsTopologicalGroup Λ] in
theorem inverse_symbol (g : Λ) (k : Momentum) (v : WeylPair × WeylPair) :
    momentumPair (A.onMomenta g k) v.1 v.2 =
      momentumPair k (B.row g⁻¹ v).1 (B.row g⁻¹ v).2 := by
  have h := B.dual g k (B.row g⁻¹ v).1 (B.row g⁻¹ v).2
  change momentumPair _ (B.row g (B.row g⁻¹ v)).1 (B.row g (B.row g⁻¹ v)).2 = _ at h
  rwa [← B.row_mul,mul_inv_cancel,B.row_one] at h

include B in
theorem chart_momentum (k : Momentum) : Continuous fun g => A.onMomenta g k := by
  let q := fun i j g => momentumPair (A.onMomenta g k) (spinUnit i) (spinUnit j)
  have h (i j : Fin 2) : Continuous (q i j) :=
    ((weyl_pair_continuous (momentumPair k)).comp
      ((row_orbit B (spinUnit i,spinUnit j)).comp continuous_inv)).congr
        fun g => (inverse_symbol B g k (spinUnit i,spinUnit j)).symm
  let p := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  suffices hc : Continuous fun g => p (A.onMomenta g k) from p.symm.continuous.comp hc
  have h₀ := Complex.continuous_re.comp (h 0 0)
  have h₃ := Complex.continuous_re.comp (h 1 1)
  have d (g) := momentumPair_recover (A.onMomenta g k)
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((h₀.add h₃).div_const 2).congr fun g => (d g).1.symm
  · exact (Complex.continuous_re.comp (h 1 0)).congr fun g => (d g).2.1.symm
  · exact (Complex.continuous_im.comp (h 1 0)).congr fun g => (d g).2.2.1.symm
  · exact ((h₀.sub h₃).div_const 2).congr fun g => (d g).2.2.2.symm

include B in
theorem cap_exists : Nonempty (CapLift A) := by
  have hc (p : FourMomentum) : Continuous fun g => A.momentum g p := by
    have h := splitPosition_continuous.comp (chart_momentum B (jointVector p))
    change Continuous fun g => splitPosition (jointVector
      (A.momentum g (splitPosition (jointVector p)))) at h
    simpa only [split_joint] using h
  obtain ⟨r,hu,ht,hr⟩ := A.rotation_chart hc
  exact ⟨⟨fun u b => r (u,b),hu,ht,fun u b _ => hr (u,b)⟩⟩

#print axioms XuGap.NativeSchwartz.inverse_symbol
#print axioms XuGap.NativeSchwartz.chart_momentum
#print axioms XuGap.NativeSchwartz.cap_exists
end XuGap.NativeSchwartz
