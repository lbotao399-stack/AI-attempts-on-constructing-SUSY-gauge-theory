import LocalBounds.PhysicalTensor
/-! A pair of finite direction lists, common to all the original sites. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
local notation "OpH" => H →L[ℂ] H
local notation "lo" => 𝓝[>] (0:ℝ)
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul




theorem Compose.physical_orders (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (var : rawVariations F q) (law : dottedLaw q T) :
    ∃ S U : Finset ℂ,
      (∀ c ∈ S, axisSample T M encode 1 (D1.mix (bar (1,c)) (D1.jz M (1,c))) c) →
      ∀ B : BoostCover.Tensor 4 0 →ₗ[ℂ] V,
        (∀ c ∈ U, axisSample T M encode 2 (B (fourDotted (1,c))) c) →
        (∀ i k, M.J i k ∈ powerSpace read 2) ∧ ∀ y, B y ∈ powerSpace read 3 := by
  have j₁ : BoostCover.weight 1 1 = 1 := by norm_num [BoostCover.weight]
  have j₂ : BoostCover.weight 4 0 = 2 := by norm_num [BoostCover.weight]
  obtain ⟨S,sample⟩ := angular_orders loc cyclic a G same test T unit mul strong motion var law 1 1
    (by rw [j₁];norm_num)
  obtain ⟨U,primitive⟩ := angular_orders loc cyclic a G same test T unit mul strong motion var law 4 0
    (by rw [j₂];norm_num)
  rw [j₁,show (1:ℝ) + 1 = 2 by norm_num] at sample
  rw [j₂,show (2:ℝ) + 1 = 3 by norm_num] at primitive
  refine ⟨S,U,fun hJ B hB => ⟨?_,?_⟩⟩
  · intro i k
    rw [← current_component M i k]
    exact sample (currentTensor M) (fun c hc => by rw [current_extreme];exact hJ c hc) _
  · exact primitive B (fun c hc => by rw [← four_chart];exact hB c hc)

#print axioms XuGap.Compose.physical_orders
end XuGap
