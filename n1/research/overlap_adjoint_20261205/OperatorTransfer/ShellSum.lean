import OddPower
import FixedLimit
import CenteredPoint

/-!
# From uniform annular bounds to the whole even block

The first transfer radius is 4e, giving the exact plateau on
both legs of the e band. The loss is the sum of the geometric
sequence 2, 1, 1/2, ... of square roots of the relative radii.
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

open UniformGradient Asymptotics
local notation "lo" => 𝓝[>] (0:ℝ)

theorem annular_step (m : Motion s) (he : 0 < e) (B : OpH) (j : ℕ) :
    operatorTest m e (atScale shell e (4/(2^j)^2)) B =
      unitCut.cut ((m.tr e).orbit B) (shellRadius (4*e) j) -
      unitCut.cut ((m.tr e).orbit B) (shellRadius (4*e) (j+1)) := by
  have hs : 0 < (4:ℝ)/(2^j)^2 := by positivity
  have h₀ : 1/(e*(4/(2^j)^2)) = shellRadius (4*e) j := by
    rw [shellRadius,Nat.mul_comm,pow_mul]
    field_simp
    ring
  have h₁ : 4/(e*(4/(2^j)^2)) = shellRadius (4*e) (j+1) := by
    rw [shellRadius,Nat.mul_comm,pow_mul,pow_succ]
    field_simp
    ring
  rw [← h₀,← h₁]
  exact shell_eq (operatorOrbit m) B he hs

theorem weight_step (j : ℕ) :
    √((4:ℝ)/(2^j)^2) = 2 * (1/2:ℝ)^j := by
  rw [Real.sqrt_div (by norm_num),Real.sqrt_sq (by positivity),one_div,inv_pow]
  rw [show √(4:ℝ) = 2 from by norm_num [Real.sqrt_eq_iff_eq_sq]]
  ring

def annularPower (m : Motion s) (B : ℝ → OpH) (d : ℝ) (f : CompactTransfer) : Prop :=
  ∃ C : ℝ, ∀ e ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
    ‖operatorTest m e (atScale f e ρ) (B e)‖ ≤ C * e^d * √ρ

include unit mul strong cov in
theorem sum_shells (loc : P.Local g pos t) (cyclic : (P.build g pos t loc).HilbertCyclic)
    (ha : P.parity a = false) (hz : (P.point a).form s.Ω s.Ω = 0)
    {d : ℝ} (h : annularPower m (P.point a).block d shell) :
    (P.point a).block =O[lo] (fun E : ℝ => E^d) := by
  obtain ⟨C,hC⟩ := h
  refine IsBigO.of_bound (4*C) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
  have hp := he.1
  let B := (P.point a).block e
  let U := fun j => unitCut.cut ((m.tr e).orbit B) (shellRadius (4*e) j)
  have step (j : ℕ) : ‖U j - U (j+1)‖ ≤ (2*C*e^d) * (1/2:ℝ)^j := by
    dsimp only [U]
    rw [← annular_step m hp]
    have a := hC e he (4/(2^j)^2) (by positivity)
    rw [weight_step] at a
    exact a.trans_eq (by ring)
  have ht := geometric g cyclic hp (closed_point g pos loc ha hz hp)
    (R := shellRadius (4*e)) (fun j => by unfold shellRadius; positivity)
    (radii_grow (by positivity)) (by norm_num : (1/2:ℝ) < 1) step
  have h₀ : U 0 = B := by
    have a := block_read g pos T unit mul strong cov hp B
    change offsetRead (((m.tr e).orbit B) ∘ coordinates) 0 _ = B at a
    rw [low_read] at a
    simpa only [U,shellRadius,mul_zero,pow_zero] using a
  change ‖B‖ ≤ _
  rw [← h₀,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact (ht.2 0).trans_eq (by ring)

#print axioms XuGap.EnergyUnits.annular_step
#print axioms XuGap.EnergyUnits.weight_step
#print axioms XuGap.EnergyUnits.sum_shells
end EnergyUnits
end XuGap
