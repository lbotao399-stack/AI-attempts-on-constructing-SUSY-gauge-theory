import LocalBounds.PhysicalTensor
import LocalBounds.MixedVector
import LocalBounds.OddOrders
/-! The full primitive in the original point space, not a new operator with a
postulated infrared estimate. Both rows use the same rotated B* component. -/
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




variable {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V} {L : Finset UniformGradient.Chart}

def Compose.primitiveRow (M : PointMultiplet q.physical V τ)
    (B : BoostCover.Tensor 4 0 →ₗ[ℂ] V) (z : Z) (i : Fin 2) (y : Z) :=
  det y (perp z) • plusWeight z i • B (fourDotted z) + det z y • mixedVector M z i

def Compose.primitiveVector (M : PointMultiplet q.physical V τ)
    (B : BoostCover.Tensor 4 0 →ₗ[ℂ] V) (z : Z) (w : Spacetime) :=
  primitiveRow M B z 0 (firstRow w) + primitiveRow M B z 1 (secondRow w)

theorem Compose.test_primitive_row (rot : primitiveTensor M R encode B)
    (hz : det z (perp z) = 1) (f : hookTests.compact) (i : Fin 2) (y : Z) :
    testLinear M (encode f) (primitiveRow M B z i y) =
      rowPrimitive (M.fz (encode f)) z (perp z)
        (M.smear (encode f) false (R (spinTurn z hz) M.Bstar)) i y := by
  rw [primitiveRow,map_add,map_smul,map_smul,map_smul,test_mixed,rowPrimitive,rot z hz f]
  rfl

theorem Compose.test_primitive (rot : primitiveTensor M R encode B)
    (hz : det z (perp z) = 1) (f : hookTests.compact) (w : Spacetime) :
    D1.tested M (encode f) (primitiveVector M B z w) =
      offsetPrimitive (M.fz (encode f)) z (perp z)
        (M.smear (encode f) false (R (spinTurn z hz) M.Bstar)) w := by
  change testLinear M (encode f) _ = _
  rw [primitiveVector,map_add,test_primitive_row rot hz,test_primitive_row rot hz]
  rfl

theorem Compose.vector_order
    (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (hJ : ∀ i k, M.J i k ∈ powerSpace read 2)
    (hB : ∀ y, B y ∈ powerSpace read 3)
    (ha : diag (odd M) z ∈ powerSpace read (5/2)) (w : Spacetime) :
    primitiveVector M B z w ∈ powerSpace read 3 := by
  let U := powerSpace read 3
  have h (i : Fin 2) (y : Z) : primitiveRow M B z i y ∈ U :=
    U.add_mem (U.smul_mem _ (U.smul_mem _ (hB _))) (U.smul_mem _ (mixed_order G same hJ ha i))
  exact U.add_mem (h 0 _) (h 1 _)

theorem Compose.primitive_power (loc : F.Local g q.positive hookTests)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (rot : primitiveTensor M R encode B)
    (hJ : ∀ i k, M.J i k ∈ powerSpace read 2)
    (hB : ∀ y, B y ∈ powerSpace read 3)
    (p : Probe L) (h : compactFields M R encode v ℓ (companion p) p.w)
    (ha : F.parity (ℓ 1) = true) (wt : siteWeights T F p ℓ) :
    singlePower (F.point (ℓ 3)) 3 := by
  have low := null_power g q.positive T unit mul strong motion loc ha (probe_axis p) wt.2.1
  have hh := diagonal_order loc a G same test (fun f => (h f).2.1) low
  have hread : ∀ e, 0 < e → (F.point (ℓ 3)).block e =
      read e (primitiveVector M B p.spinor (coordinates p.w)) :=
    fun e he => packet_match loc a he (G e he) (same e he).2 (test e he)
      (fun f => (h f).2.2.2.trans (test_primitive rot (companion p) f _).symm)
  exact (power_read hread (by norm_num : (0:ℝ) ≤ 3)).mpr (vector_order G same hJ hB hh _)

#print axioms XuGap.Compose.test_primitive_row
#print axioms XuGap.Compose.test_primitive
#print axioms XuGap.Compose.vector_order
#print axioms XuGap.Compose.primitive_power
end XuGap
