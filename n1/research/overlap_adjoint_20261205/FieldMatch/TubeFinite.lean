import TubeOrbit

/-! # A single finite family of rotated columns suffices for all current derivatives -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}



open Matrix
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable [MeasurableSpace G] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {g : G}

def tubeOrbit (u : WeylPair) (r : SU2) := tubeWeights (tubeColumn r.val u)

theorem tube_orbit_span {z : UniformGradient.Z} (hz : UniformGradient.det z (perp z) = 1) :
    tubeChannels = Submodule.span ℂ (range (tubeOrbit (components (bar z)))) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u,rfl⟩
    by_cases hu : u = 0
    · rw [hu,show tubeWeights 0 = 0 by funext i j k; simp [tubeWeights]]
      exact Submodule.zero_mem _
    obtain ⟨r,w,hw,h⟩ := tube_normalize hu
    obtain ⟨s,hs⟩ := tube_transitive hz hw
    rw [h,← hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self s))
  rintro _ ⟨r,rfl⟩
  exact tube_weight_mem _

theorem tube_finite_turns {z : UniformGradient.Z} (hz : UniformGradient.det z (perp z) = 1) :
    ∃ (n : ℕ) (r : Fin n → SU2) (j : Fin n), r j = 1 ∧
      tubeChannels ≤ Submodule.span ℂ (range (fun i => tubeOrbit (components (bar z)) (r i))) := by
  classical
  let u := components (bar z)
  obtain ⟨b,hb,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range (tubeOrbit u))
  choose f hf using hb
  refine ⟨_,Fin.cons (α := fun _ => SU2) 1 f,0,rfl,?_⟩
  refine le_trans ((tube_orbit_span hz).trans hs.symm).le ?_
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ,by simp only [Fin.cons_succ]; exact hf i⟩

theorem tube_column_diff (a b c : ℂ) (u : WeylPair) :
    DifferentiableAt ℝ (fun t => tubeColumn (spinArc a b c t) u) 0 := by
  have h := ((spin_arc_inverse a b c).differentiable le_rfl) 0
  have e (i j : Fin 2) := differentiableAt_pi.mp (differentiableAt_pi.mp h i) j
  apply differentiableAt_pi.mpr
  intro i
  simp only [tubeColumn,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.transpose_apply]
  exact ((e 0 i).mul_const _).add ((e 1 i).mul_const _)

#print axioms XuGap.EnergyUnits.tube_orbit_span
#print axioms XuGap.EnergyUnits.tube_finite_turns
#print axioms XuGap.EnergyUnits.tube_column_diff

end EnergyUnits
end XuGap
