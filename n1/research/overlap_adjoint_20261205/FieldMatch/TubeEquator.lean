import TubeClosed

/-! # Derivation of the interior plane criterion for the physical current at every positive energy -/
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

variable {φ : V} {u : WeylPair} {z : UniformGradient.Z} {v : Momentum} {n : ℕ}
    (A : SpinMultiplet C B₀ R₀)

open Continuum (Sector Motion Generators PointFamily Charges)
variable {s : Sector J.resolution.smooth} {m : Motion s} {g₀ : Generators m}
    {Λ : Type*} {Ψ : PointFamily m Λ} (q : Charges g₀ Ψ.grade)

variable {r : Fin n → SU2}

theorem tube_edge_planes (eq : q.physical = Z₀.fields.susy)
    (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (hz : UniformGradient.det z (perp z) = 1) (w : Momentum)
    (hx : spinTestVector J T d x) (hy : spinTestVector J T d y) :
    edge_planes (cap_product C φ z d) w (spinProbe x y) := by
  obtain ⟨n,r,j,hj,span⟩ := tube_finite_turns hz
  obtain ⟨e,he,g,_⟩ := spinTest_cut strong hx
  refine ⟨n,fun i => tubeTurn (r i),j,tubeSpan C φ z d T r,
    fun i => tube_turn_time (r i),?_,
    tube_six_planes (Ψ := Ψ) A q eq invar spin unit mul strong span (he.trans g).le,?_⟩
  · change tubeTurn (r j) w = w
    rw [hj]
    exact spin_coordinates_one w
  apply Submodule.subset_span
  refine ⟨x,y,components (bar z),hx,hy,?_⟩
  intro t v hv
  change spinProbe x y (cap_product C φ z d t (tubeTurn (r j) v)) = _
  rw [hj,show tubeTurn 1 v = v from spin_coordinates_one v]
  have h : 0 < (ordered_coordinates t v).1 := by
    rw [ordered_components]
    exact mul_pos (Real.exp_pos _) hv
  rw [cap_product,← tube_mixed_slice C _ _ d h,tubeSample,tube_current]
  rfl

theorem physical_equator_planes (eq : q.physical = Z₀.fields.susy)
    (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (hz : UniformGradient.det z (perp z) = 1) (w : Momentum) (hd : 0 < d) :
    equator_planes C φ z w d := by
  intro x η hη
  obtain ⟨e,he,h⟩ := exists_between hη
  obtain ⟨u,hu,lim⟩ := spin_spectral_density (Ψ := Ψ) q eq spin unit mul strong hd he (x:H)
  exact ⟨e,he.le,h,fun i => spinProbe (u i) (u i),spin_probe_limit lim,
    fun i => tube_edge_planes (Ψ := Ψ) A q eq invar spin unit mul strong hz w (hu i) (hu i)⟩

#print axioms XuGap.EnergyUnits.tube_edge_planes
#print axioms XuGap.EnergyUnits.physical_equator_planes

end EnergyUnits
end XuGap
