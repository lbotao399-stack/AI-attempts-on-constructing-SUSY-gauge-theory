import TubeChain

/-! # The six infinitesimal identities on one common family of smooth test vectors -/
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

theorem tube_strict_band (eq : q.physical = Z₀.fields.susy) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v)) (hx : spinTestVector J T d x)
    (a b c : ℂ) : J.cut d x = x ∧
      ∀ᶠ l in 𝓝 (0:ℝ), J.cut d (T (spinArc a b c l) x) = T (spinArc a b c l) x := by
  obtain ⟨e,he,h,hx⟩ := spinTest_cut strong hx
  refine ⟨tube_band_up hx h.le,?_⟩
  have ht : Tendsto (spinArc a b c) (𝓝 0) (𝓝 1) := by
    simpa only [spin_arc_start] using (spin_arc_cont a b c).tendsto 0
  simpa only [hx] using ht.eventually (spin_carry (Ψ := Ψ) q eq spin unit mul strong he.le h x)

theorem tube_identity (eq : q.physical = Z₀.fields.susy)
    (invar : ∀ r, A.act r φ = φ) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (hx : spinTestVector J T d x) (hy : spinTestVector J T d y) (u : WeylPair)
    {i j : Fin 4} (ij : i < j) :
    ∃ (x' y' : H) (l : TubeSlots) (k : ℂ), spinTestVector J T d x' ∧
      spinTestVector J T d y' ∧ l ∈ tubeChannels ∧ ∀ t, ∀ v : Momentum, 0 < v 0 →
      fderiv ℝ (tubeSample C φ d x y (tubeWeights u) t) v (tubePlane i j v) =
        k * (tubeSample C φ d x y l t v + tubeSample C φ d x y' (tubeWeights u) t v +
          tubeSample C φ d x' y (tubeWeights u) t v) := by
  obtain ⟨a,b,c,k,hk,vel⟩ := tube_six i j ij
  obtain ⟨x',hx',dx⟩ := spinTest_deriv mul strong hx (spin_arc_cont a b c)
    (spin_arc_start a b c) (spin_arc_inverse a b c)
  obtain ⟨y',hy',dy⟩ := spinTest_deriv mul strong hy (spin_arc_cont a b c)
    (spin_arc_start a b c) (spin_arc_inverse a b c)
  obtain ⟨l,hl,dl⟩ := tube_channel_tangent _ (tube_column_diff a b c u)
  obtain ⟨cx,tx⟩ := tube_strict_band (Ψ := Ψ) q eq spin unit mul strong hx a b c
  obtain ⟨cy,ty⟩ := tube_strict_band (Ψ := Ψ) q eq spin unit mul strong hy a b c
  refine ⟨x',y',l,k⁻¹,hx',hy',hl,?_⟩
  intro t v hv
  have h := tube_sample_chain C φ d u x y t hv (vel t v)
  have f := tube_turned_chain C φ d u unit dx dy dl t hv
  have g : ∀ᶠ l in 𝓝 (0:ℝ), tubeInside (tubePull (spinArc a b c l) t v) := by
    apply (tube_pull_deriv a b c t v).continuousAt.eventually
    apply tube_open.mem_nhds
    change tubeInside (tubePull (spinArc a b c 0) t v)
    rw [spin_arc_start,tube_pull_one]
    exact tube_ray_inside t hv
  apply mul_left_cancel₀ hk
  rw [mul_inv_cancel_left₀ hk]
  apply h.unique
  apply f.congr_of_eventuallyEq
  filter_upwards [tx,ty,g] with s sx sy hs
  exact tube_spin A invar spin u t hv hs cx cy sx sy

#print axioms XuGap.EnergyUnits.tube_strict_band
#print axioms XuGap.EnergyUnits.tube_identity

end EnergyUnits
end XuGap
