import SpatialFrequency
import WordBox
import LocalBounds.SpinOdd

/-!
# Uniform anisotropic transfer for an odd field

The spatial Fourier insertion uses the representative of the
boosted frequency, without changing the physical orbit or its two
external legs. The square root of the volume gains six powers of t.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H


open Compose SpatialInsertion
attribute [local instance] spinTopology

variable (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {F K u ρ L : ℝ} {n : Spatial}

variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} {a : Λ}


open UniformGradient
variable {z : Z} {α : ℝ}

def oddPatch (m : Motion s) (hd : det z (perp z) = 1) (l : ℕ)
    (B : ℝ → OpH) : Prop :=
  ∀ f : CompactTransfer, ∃ C : ℝ, 0 ≤ C ∧
    ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1, ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1,
    ‖operatorTest m e (pullTest (zoom hd he.1 ht.1) f) (B e)‖ ≤
      C * (e^(l+1) * √e) * t^6

include g pos unit mul strong cov in
theorem narrow_odd (hz : direction z 0 = 1) (hd : det z (perp z) = 1)
    (A : Point s) (l : ℕ) (wt : spinWeight T (rayAxis z) ((l:ℝ)+1/2) A)
    (hf : 0 ≤ F)
    (smear : ∀ R : Spatial ≃ₗᵢ[ℝ] Spatial, ∀ b : Fin 3 → ℝ, (∀ i, 0 < b i) →
      ‖∫ y, boxKernel spatialKernel b 0 y •
        (m.tr 1).orbit (A.block 1) (merge (0,R y))‖ ≤ F * √(b 0 * b 1 * b 2)) :
    oddPatch m hd l A.block := by
  intro f
  obtain ⟨M,hM⟩ := f.compact.isBounded.exists_norm_le
  let K := max 1 M
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hf' : 0 ≤ kernelNorm f := integral_nonneg fun _ => norm_nonneg _
  refine ⟨kernelNorm f * F * K^((3:ℝ)/2),by positivity,fun u hu t ht => ?_⟩
  let n := rayAxis z
  have hn := ray_axis_unit hz
  obtain ⟨R,hR⟩ := choose_axes hn
  let x := fun y : Spatial => merge (0,R y)
  have hx : Continuous x := merge.continuous.comp (continuous_const.prodMk R.continuous)
  let V := T (Compose.spinBoost n u)
  have hV := band_spin g pos T unit mul strong cov hn hu
  obtain ⟨hb,hw⟩ := contractions s hu.1 V
  let W := V.toContinuousLinearEquiv.toContinuousLinearMap * s.P u
  let Z₀ := fun k => (m.tr u).orbit (A.block u) (coordinates k)
  let Y := fun y => (m.tr 1).orbit (A.block 1) (x y)
  have step (y) : Z₀ (pull R n u 1 y) =
      (↑(u^((l:ℝ)+1/2)) : ℂ) • (ContinuousLinearMap.adjoint W * Y y * W) := by
    dsimp only [Z₀]
    rw [physical_pull R hn hu.1,one_smul,← real_packet hu.1]
    exact between m A hu.1 V hV (spinTest (Compose.spinBoost n u))
      (cov _) _ (wt u hu) (x y)
  let f₀ := pullTest (zoom hd hu.1 ht.1) f
  have phase' : ∀ k, f₀.f k ≠ 0 → ∃ q : Momentum, ‖q‖ ≤ K * (u*t^4) ∧
      ∀ y, offsetPhase (pull R n u 1 y) k = spatialPhase (boostSpace u q) y := by
    intro k hc
    obtain ⟨b,p,rfl⟩ := SpatialInsertion.split k
    obtain ⟨v,hv,eq⟩ := spatial_representative hz hd hu ht R hR b p
    refine ⟨v,hv.trans ?_,fun y => ?_⟩
    · rw [mul_comm K]
      have h₀ := hu.1
      exact mul_le_mul_of_nonneg_left ((hM _ (subset_closure (s := Function.support _) hc)).trans
        (le_max_right _ _)) (by positivity)
    · rw [eq,pull_phase R hR,one_mul,one_smul]
  have h₀ := hu.1
  have h₁ := ht.1
  have h₂ := SpatialInsertion.box (A := Z₀) (D := Y) f₀ hu
    (mul_pos hk (by positivity : 0 < u*t^4)) (pull_cont R n u 1) phase'
    (((m.tr u).differentiable _).continuous.comp coordinates.continuous)
    (fun _ => (m.tr u).bound _ _)
    (((m.tr 1).differentiable _).continuous.comp hx)
    (fun _ => (m.tr 1).bound _ _)
    (translated (m.tr u) (A.block u) (fun _ => rfl) _ _ hb hw step) (smear R)
  refine h₂.trans_eq ?_
  change kernelNorm (pullTest _ _) * _ = _
  rw [pull_cost,SpatialInsertion.power h₀ (by positivity : 0 < t^4) hk l,
    show √(t^4) = t^2 by rw [show t^4 = (t^2)^2 by ring,Real.sqrt_sq (by positivity)]]
  ring

#print axioms XuGap.EnergyUnits.narrow_odd
end EnergyUnits
end XuGap
