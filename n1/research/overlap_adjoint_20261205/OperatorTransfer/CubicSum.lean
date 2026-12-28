import NullLimit
import LocalBounds.SpinVacuum
import LocalBounds.SpinOdd
import XuGap.Subdivision

/-!
# From one fixed anisotropic shell to a cubic point bound

The weight removes the vacuum value. The finite partition is fixed
before both small parameters. The geometric series has sum two.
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


variable {z : Z}

def cubicPatch (m : Motion s) (hd : det z (perp z) = 1) (B : ℝ → OpH)
    (f : CompactTransfer) : Prop :=
  ∃ C : ℝ, ∀ e, ∀ he : e ∈ Ioc (0:ℝ) 1, ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1,
    ‖operatorTest m e (pullTest (zoom hd he.1 ht.1) f) (B e)‖ ≤ C * e^3 * t

theorem cubic_pieces {hd : det z (perp z) = 1} {B : ℝ → OpH}
    {n : ℕ} (f : Fin n → CompactTransfer) (eq : ∀ k, ∑ i, (f i).f k = nullShell.f k)
    (h : ∀ i, cubicPatch m hd B (f i)) : cubicPatch m hd B nullShell := by
  choose C hC using h
  refine ⟨∑ i, C i,fun e he u hu => ?_⟩
  let A := zoom hd he.1 hu.1
  have hg : (pullTest A nullShell).f = ∑ i, (pullTest A (f i)).f := by
    funext k
    rw [Finset.sum_apply]
    exact (eq (A k)).symm
  rw [← transfer_line,hg,map_sum,Finset.sum_mul,Finset.sum_mul]
  simp only [transfer_line]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i e he u hu)

include g mul cov in
theorem weight_two_center (w : spinWeight T n 2 (P.point a)) :
    (P.point a).form s.Ω s.Ω = 0 := by
  have u := spin_vacuum g T mul cov (Compose.spinBoost n (1/2))
  have hu : (1/2:ℝ) ∈ Ioc (0:ℝ) 1 := by constructor <;> norm_num
  have h := w _ hu s.Ω s.Ω s.Ω s.Ω u u
  rw [real_packet hu.1] at h
  have c : (↑((1/2:ℝ)^(2:ℝ)):ℂ) ≠ 1 := by norm_num
  exact (mul_eq_zero.mp (show ((↑((1/2:ℝ)^(2:ℝ)):ℂ) - 1) * (P.point a).form s.Ω s.Ω = 0 by
    rw [sub_mul,one_mul,← h,sub_self])).resolve_left (sub_ne_zero.mpr c)

include unit mul strong cov in
theorem cubic_point (loc : P.Local g pos t) (cyclic : (P.build g pos t loc).HilbertCyclic)
    (even : P.parity a = false) (wt : spinWeight T n 2 (P.point a))
    {hd : det z (perp z) = 1} (h : cubicPatch m hd (P.point a).block nullShell) :
    (P.point a).block =O[lo] (fun E : ℝ => E^(3:ℝ)) := by
  obtain ⟨C,hC⟩ := h
  refine IsBigO.of_bound (2*C) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with e he
  let B := (P.point a).block e
  let U := narrow m hd he.1 B
  have step (j) : dist (U j) (U (j+1)) ≤ C * e^3 * (1/2:ℝ)^j := by
    dsimp only [U]
    rw [dist_eq_norm,narrow_diff]
    exact hC e he (radius j) (radius_small j)
  have h₀ := closed_point g pos loc even (weight_two_center g T mul cov wt) he.1
  have h₁ : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ h₁ step)
  have h₂ := narrow_zero g pos loc cyclic hd he h₀ hY
  subst Y
  have hp := dist_le_of_le_geometric_of_tendsto _ _ h₁ step hY 0
  rw [dist_zero_right,show U 0 = B from narrow_first g pos T unit mul strong cov hd he B] at hp
  rw [Real.norm_of_nonneg (by have := he.1; positivity)]
  rw [show e^(3:ℝ) = e^3 by exact_mod_cast Real.rpow_natCast e 3]
  exact hp.trans_eq (by ring)

#print axioms XuGap.EnergyUnits.cubic_pieces
#print axioms XuGap.EnergyUnits.weight_two_center
#print axioms XuGap.EnergyUnits.cubic_point
end EnergyUnits
end XuGap
