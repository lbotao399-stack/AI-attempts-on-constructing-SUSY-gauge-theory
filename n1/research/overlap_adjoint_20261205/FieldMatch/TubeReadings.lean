import TubeIdentity

/-! # Continuous readings of the finite orbit on the open upper half space -/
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

def tubeList (C : MultipletChart Z₀ F) (φ : V) (z : UniformGradient.Z)
    (d : ℝ) (r : Fin n → SU2) (t : ℝ) :=
  cone_orbit (fun i => tubeTurn (r i)) (cap_product C φ z d t)

def tubeProbes (C : MultipletChart Z₀ F) (φ : V) (z : UniformGradient.Z) (d : ℝ)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (r : Fin n → SU2) : Set ((Fin n → Op H) →L[ℂ] ℂ) :=
  {D | ∃ (x y : H) (u : WeylPair), spinTestVector J T d x ∧ spinTestVector J T d y ∧
    ∀ t, ∀ v : Momentum, 0 < v 0 →
      D (tubeList C φ z d r t v) = tubeSample C φ d x y (tubeWeights u) t v}

def tubeSpan (C : MultipletChart Z₀ F) (φ : V) (z : UniformGradient.Z) (d : ℝ)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (r : Fin n → SU2) :=
  Submodule.span ℂ (tubeProbes C φ z d T r)

theorem tube_reach (invar : ∀ g, A.act g φ = φ) (spin : spinMatch B₀ T)
    (strong : ∀ v, Continuous (fun h => T h v))
    (hx : spinTestVector J T d x) (hy : spinTestVector J T d y)
    (span : tubeChannels ≤ Submodule.span ℂ (range (fun i => tubeOrbit (components (bar z)) (r i))))
    {b : TubeSlots} (hb : b ∈ tubeChannels) :
    ∃ D ∈ tubeSpan C φ z d T r, ∀ t, ∀ v : Momentum, 0 < v 0 →
      D (tubeList C φ z d r t v) = tubeSample C φ d x y b t v := by
  have test (w : H) (hw : spinTestVector J T d w) : J.cut d w = w := by
    obtain ⟨e,_,he,h⟩ := spinTest_cut strong hw
    exact tube_band_up h he.le
  have m := span hb
  clear hb
  induction m using Submodule.span_induction with
  | mem b g =>
    obtain ⟨i,rfl⟩ := g
    let p := (T (r i).val).symm
    let D : (Fin n → Op H) →L[ℂ] ℂ := (spinProbe (p x) (p y)).comp (ContinuousLinearMap.proj i)
    have h : ∀ t, ∀ v : Momentum, 0 < v 0 → D (tubeList C φ z d r t v) =
        tubeSample C φ d x y (tubeOrbit (components (bar z)) (r i)) t v :=
      fun t _ hv => tube_rotated_sample A invar spin z (r i) (test x hx) (test y hy) t hv
    exact ⟨D,Submodule.subset_span (show D ∈ tubeProbes C φ z d T r from
      ⟨x,y,_,hx,hy,h⟩),h⟩
  | zero =>
    refine ⟨0,(tubeSpan C φ z d T r).zero_mem,?_⟩
    intro t v hv
    rw [tube_sample C φ d x y _ t hv,map_zero,map_zero]
    rfl
  | add b c _ _ ib ic =>
    obtain ⟨D,hD,eD⟩ := ib
    obtain ⟨E,hE,eE⟩ := ic
    refine ⟨D+E,(tubeSpan C φ z d T r).add_mem hD hE,?_⟩
    intro t v hv
    rw [ContinuousLinearMap.add_apply,eD t v hv,eE t v hv]
    simp only [tube_sample C φ d x y _ t hv,map_add]
  | smul k b _ ib =>
    obtain ⟨D,hD,eD⟩ := ib
    refine ⟨k • D,(tubeSpan C φ z d T r).smul_mem _ hD,?_⟩
    intro t v hv
    rw [ContinuousLinearMap.smul_apply,eD t v hv]
    simp only [tube_sample C φ d x y _ t hv,map_smul]

#print axioms XuGap.EnergyUnits.tube_reach

end EnergyUnits
end XuGap
