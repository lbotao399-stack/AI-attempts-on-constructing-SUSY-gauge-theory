import AllSpinors
import OddPower
import ScalarPower
import OffsetPower

/-!
# Removing the null normalization and deriving the first three powers

Use only compact field identities on covered charts. The same
concentrating tests recover the point block after linear combination.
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

variable {g : Generators m} {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {P : PointFamily m Λ} (q : Charges g P.grade)
    (T : SL2 → H ≃ₗᵢ[ℂ] H) (unit : ∀ v, T 1 v = v)
    (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (cov : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {K u ρ L : ℝ} {n : Spatial}
    {v : ℂ} {I : Finset UniformGradient.Chart} {M R : ℝ} {d : ℕ}
    {W : ℕ → Ops D}
open UniformGradient

open Asymptotics Displace.Terms
local notation "lo" => 𝓝[>] (0:ℝ)

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {M₀ : PointMultiplet q.physical V τ} {R₀ : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {ℓ : Fin 4 → Λ} {a : Λ}


omit [CompleteSpace H] in
theorem null_scale {S₀ : Superalgebra D} (F : FZ S₀) (x : Z) (z : ℂ) :
    nullField F (z • x) = (conj z * z * z) • nullField F x := by
  simp only [nullField,rowField,spinVariation,spinCurrent,LinearMap.add_apply,
    LinearMap.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,map_mul,map_add,map_smul]
  module

include unit mul strong cov in
theorem null_power (loc : P.Local g q.positive hookTests)
    (fields : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L, ∃ l : Fin 4 → Λ,
      compactFields (F := P) M₀ R₀ encode v l (companion p) p.w ∧ P.parity (l 1) = true ∧
      spinWeight T (rayAxis p.spinor) (3/2) (P.point (l 1)))
    (x : Z) (hx : x ≠ 0) :
    (fun f : hookTests.compact => nullField (M₀.fz (encode f)) x) ∈ smearPowers s (5/2) := by
  obtain ⟨L,hL,p,hp⟩ := probe_for_spinor hx
  obtain ⟨l,h,odd,wt⟩ := fields L hL p
  have hi := odd_power g q.positive T unit mul strong cov loc odd 1 (probe_axis p)
    (by norm_num; exact wt)
  rw [show ((1:ℕ):ℝ) + 1 + 1/2 = 5/2 by norm_num] at hi
  have hc := power_of_point g q.positive (P := P) (a := l 1)
    (X := fun f => nullField (M₀.fz (encode f)) p.spinor) (fun f => (h f).2.1) hi
  have hz := mul_ne_zero (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr p.factor_ne) p.factor_ne) p.factor_ne
  have eq : (fun f : hookTests.compact => nullField (M₀.fz (encode f)) p.spinor) =
      (conj p.factor * p.factor * p.factor) •
        (fun f : hookTests.compact => nullField (M₀.fz (encode f)) x) := by
    funext f
    rw [Probe.spinor,null_scale,hp]
    rfl
  rw [eq] at hc
  simpa only [inv_smul_smul₀ hz] using
    (smearPowers s (5/2)).smul_mem (conj p.factor * p.factor * p.factor)⁻¹ hc

#print axioms XuGap.EnergyUnits.null_scale
#print axioms XuGap.EnergyUnits.null_power
end EnergyUnits
end XuGap
