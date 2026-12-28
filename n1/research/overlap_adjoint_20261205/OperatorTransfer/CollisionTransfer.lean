import EvenTransfer
import LocalBounds.WeylLaw
import LocalBounds.HighSum

/-!
# The local even and higher-spin parts of a collision

The inequalities are simultaneous in all positive widths. The
exceptional energies come solely from the given eventual identities.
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

local notation "lo" => 𝓝[>] (0:ℝ)

theorem unit_whole (h : wholeBounds s W M d) :
    wholeBounds (sector s zero_lt_one) W M d := by
  refine ⟨h.1,fun e he => ?_⟩
  simpa only [cut_units s zero_lt_one he,div_one] using
    (show CauchySeq (fun i => cutAt s e (W i)) ∧ ∀ j, ‖cutAt s e (W j)‖ ≤ M*(1+e)^d
      from h.2 e he)

include unit mul strong cov in
theorem even_price (loc : P.Local g q.positive t) (var : rawVariations P q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe I) (R M : ℝ) (d : ℕ) :
    ∃ A : ℝ, ∀ r : ℝ, ∀ hr : 1 ≤ r, ∀ W : ℕ → Ops D,
      wholeBounds (sector s (zero_lt_one.trans_le hr)) W M d →
      (∀ i, LinePoly P g q.positive (diamond 0 (r*R)) false (W i)) →
      wordBoost T (rayAxis p.spinor) 2 W →
      ∀ u ∈ Ioc (0:ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
        ‖operatorTest m (u/r) (inverseAt hv p ρ (u/r)) (wordValue s W (u/r))‖ ≤ A * u^3 * √ρ := by
  obtain ⟨K,hk,small⟩ := probe_radius hv p
  obtain ⟨L,_,cost⟩ := probe_price hv p
  refine ⟨4 * (L * localityCost (2*(R+1)) (4*M) (4*M) (d+1) (d+1) outerTime *
      K^((3:ℝ)/2)),?_⟩
  intro r hr W h poly wt u hu ρ hρ
  exact even_word q T unit mul strong cov loc var hv p (probe_axis p)
    (weyl_weights q T unit mul strong cov law p) hr h poly wt hu hρ hk
    (fun k a => small _ _ (div_pos hu.1 (zero_lt_one.trans_le hr)) hρ k (Or.inr a)) (cost _ _).2

include unit mul strong cov in
theorem collision_even (loc : P.Local g q.positive t) (var : rawVariations P q)
    (law : dottedLaw q T) (hv : v ≠ 0) (p : Probe I)
    (h : wholeBounds s W M d) (poly : ∀ i, LinePoly P g q.positive (diamond 0 R) false (W i))
    (wt : wordBoost T (rayAxis p.spinor) 2 W) {X : ℝ → OpH}
    (hx : X =ᶠ[lo] wordValue s W) :
    ∃ A : ℝ, ∀ᶠ e in lo, ∀ ρ ∈ Ioc (0:ℝ) 1,
      ‖operatorTest m e (inverseAt hv p ρ e) (X e)‖ ≤ A * e^3 * √ρ := by
  obtain ⟨A,ha⟩ := even_price q T unit mul strong cov loc var law hv p R M d
  refine ⟨A,?_⟩
  filter_upwards [hx,Ioc_mem_nhdsGT zero_lt_one] with e eq he
  intro ρ hρ
  rw [eq]
  simpa only [div_one] using ha 1 le_rfl W (unit_whole h)
    (by simpa only [one_mul] using poly) wt e he ρ hρ.1

include unit mul strong cov in
theorem collision_high (loc : P.Local g q.positive t)
    (hv : v ≠ 0) (p : Probe I) {Y : ℝ → OpH} (hy : highComponents T P Y) :
    ∃ A : ℝ, ∀ᶠ e in lo, ∀ ρ ∈ Ioc (0:ℝ) 1,
      ‖operatorTest m e (inverseAt hv p ρ e) (Y e)‖ ≤ A * (e^2 * √e) * (ρ * √ρ) := by
  obtain ⟨k,l,c,hw,h⟩ := hy
  obtain ⟨K,hk,small⟩ := probe_radius hv p
  obtain ⟨L,hl,cost⟩ := probe_price hv p
  let C := fun i => L * singleCost P (l i) * K^((3:ℝ)/2)
  refine ⟨∑ i, ‖c i‖ * C i,?_⟩
  filter_upwards [h,Ioc_mem_nhdsGT zero_lt_one] with e eq he
  intro ρ hρ
  rw [eq,map_sum,Finset.sum_mul,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨odd,n,d,hn,hd,wt⟩ := hw i
  have b := single g q.positive T unit mul strong cov loc odd d hn wt
    (inverseAt hv p ρ e) he hρ.1 hk (fun j a => small e ρ he.1 hρ.1 j (Or.inl a))
    (cost e ρ).1
  have hn' : 0 ≤ C i := mul_nonneg (mul_nonneg hl (cost_nonneg _ _ _ _ _ _)) (by positivity)
  rw [map_smul,norm_smul,mul_assoc (‖c i‖) (C i),mul_assoc (‖c i‖)]
  exact mul_le_mul_of_nonneg_left
    (b.trans (SpatialInsertion.decrease he hρ.1 _ hd hn')) (norm_nonneg _)

#print axioms XuGap.EnergyUnits.unit_whole
#print axioms XuGap.EnergyUnits.even_price
#print axioms XuGap.EnergyUnits.collision_even
#print axioms XuGap.EnergyUnits.collision_high
end EnergyUnits
end XuGap
