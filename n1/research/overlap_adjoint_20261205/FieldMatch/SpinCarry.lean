import SpinSupport

/-! # Transport of the actual charged cuts by the matched spin representation -/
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



open Spectral
open Continuum (Sector Motion Generators PointFamily Charges)
variable {G ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {Z₀ : ContinuumSector J G ι} {B₀ : SpinKinematics Z₀.action}
    {s : Sector J.resolution.smooth} {m₀ : Motion s} {g₀ : Generators m₀}
    {Λ : Type*} {Ψ : PointFamily m₀ Λ} (q : Charges g₀ Ψ.grade)

theorem spin_carry (eq : q.physical = Z₀.fields.susy) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v)) (hd : 0 ≤ d) (h : d < e) (v : H) :
    ∀ᶠ g in 𝓝 (1:SL2), J.cut e (T g (J.cut d v)) = T g (J.cut d v) := by
  obtain ⟨X,ms,ν,A,action⟩ := charged_model q
  have motion := motion_match (P := Ψ) q eq spin
  let D := spinBoosts action T unit mul strong motion
  have hc (b : ℝ) (hb : 0 ≤ b) : J.cut b = A.P b := by
    rw [← physical_cut g₀ D action hb]
    apply ContinuousLinearMap.ext
    intro x
    exact (congrArg Subtype.val (DFunLike.congr_fun (shared_cut q eq hb) x)).symm
  have he : MeasurableSet (Spectral.low e) := measurableSet_le measurable_fst measurable_const
  filter_upwards [spin_on_band A D h v] with g hg
  rw [hc d hd,hc e (hd.trans h.le)]
  exact (projection_transform action (spinTest g) (T g) (motion g) he (A.P d v)).symm.trans
    (congrArg (T g) hg)

theorem spin_spectral_density (eq : q.physical = Z₀.fields.susy) (spin : spinMatch B₀ T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v)) (hd : 0 < d) (h : d < e) (v : H) :
    ∃ u : ℕ → H, (∀ i, spinTestVector J T e (u i)) ∧ Tendsto u atTop (𝓝 (J.cut d v)) :=
  spin_dense unit strong hd h
    (fun _ hb => spin_carry (Ψ := Ψ) q eq spin unit mul strong hd.le hb v)

#print axioms XuGap.EnergyUnits.spin_carry
#print axioms XuGap.EnergyUnits.spin_spectral_density

end EnergyUnits
end XuGap
