import ChiralKernel

/-!
# Constant angular mean at every nonzero Euclidean separation

The packet index may vary. Each equality precedes the limit in
that index and the choice of finite part. Imaginary time is
nonnegative, including the equator.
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


open Compose
open scoped InnerProduct
variable {g : Generators m} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {M : PointMultiplet q.physical V τ} {encode : Hook.S → τ}
    {l : Λ} {v : ℂ}

open Spectral
open scoped ENNReal
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
variable (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))

variable {a : Packet} {L : ℕ → Ops D} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem packet_value (a : Packet) (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode (scalar_vacuum M encode a) f)
    (n : ℕ) :
    ⟪s.Ω,(M.fz (encode (a.probe hookTests n))).scalar s.Ω⟫_ℂ =
      scalar_vacuum M encode a := by
  have eq := scalar_average h ⟨_,a.valid hookTests n⟩
  rw [packet_center a h,zero_add] at eq
  exact eq.trans (by rw [show (∫ x, (hookTests.val (⟨_,a.valid hookTests n⟩ : hookTests.compact) x : ℂ)) =
    1 from packet_mass a n,mul_one])

include unit mul strong motion in
theorem packet_pair (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode (scalar_vacuum M encode a) f)
    (leg : ∀ n, (L n).act = (M.fz (encode (a.probe hookTests n))).scalar)
    (j k : ℕ) {t : ℝ} (ht : 0 ≤ t) (u : Four) :
    jointPairing m ((L j).dagger.act s.Ω) ((L k).act s.Ω) (euclideanKernel t u) =
      scalar_vacuum M encode a ^ 2 := by
  have law (n : ℕ) (i : Fin 2) : q.physical.dotted i false (L n).act = 0 := by
    rw [leg,FZ.dotted_scalar]
  rw [euclidean_pair q T unit mul strong motion (L j) (L k).act (law j) (law k) ht u,
    leg,leg,packet_value a h j,packet_value a h k,pow_two]

def angularScalar (m : Motion s) (a : ℕ → Ops D) (μ : Measure Ω) (G : ℝ → ℂ) : Prop :=
  ∀ᶠ r in atTop, ∃ (t : Ω → ℝ) (u : Ω → Spatial),
    (∀ᵐ w ∂μ, 0 ≤ t w ∧ t w ^ 2 + ‖u w‖^2 = (Real.exp (-r))^2) ∧
    Tendsto (fun n => ∫ w, jointPairing m ((a n).dagger.act s.Ω) ((a n).act s.Ω)
      (euclideanKernel (t w) (0,u w)) ∂μ) atTop (𝓝 (G r))

include unit mul strong motion in
theorem scalar_mean (h : ∀ f : hookTests.compact,
    (P.read g q.positive hookTests l f).act = scalarTest M encode (scalar_vacuum M encode a) f)
    (leg : ∀ n, (L n).act = (M.fz (encode (a.probe hookTests n))).scalar)
    {G : ℝ → ℂ} (prob : IsProbabilityMeasure μ) (mean : angularScalar m L μ G)
    (fp : FinitePart) :
    fp.value G = scalar_vacuum M encode a ^ 2 := by
  haveI := prob
  apply fp.limit
  apply tendsto_const_nhds.congr'
  filter_upwards [mean] with r hr
  obtain ⟨t,u,pos,ht⟩ := hr
  symm
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  have const : (∫ _ : Ω, scalar_vacuum M encode a ^ 2 ∂μ) = scalar_vacuum M encode a ^ 2 := by simp
  rw [← const]
  apply integral_congr_ae
  filter_upwards [pos] with w hw
  exact (packet_pair T unit mul strong motion h leg n n hw.1 (0,u w)).symm

#print axioms XuGap.EnergyUnits.packet_value
#print axioms XuGap.EnergyUnits.packet_pair
#print axioms XuGap.EnergyUnits.scalar_mean
end EnergyUnits
end XuGap
