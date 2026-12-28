import LocalBounds.ActualProduct

/-!
# Separated actual products with different energy units

This is the varying-sector use of uniform_products. The identification
on the actual domain follows ActualProduct.actual_bounds and the
band extraction follows WordBounds.all_words (PhysicalFields).
Each index has its own motion and energy. Only the growth data and
the locality window are common.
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

theorem products {K : Type*} (S : K → Sector D) (U : ∀ k, Motion (S k))
    (G : ∀ k, Generators (U k)) (pos : ∀ k, ∀ v : D, 0 ≤ (⟪v,(S k).energy v⟫_ℂ).re)
    {A : K → Bool → Ops D} {p : K → Bool → Bool} {M : ℝ} {n : ℕ}
    (hM : 0 ≤ M) (h : ∀ k i, cutGrowth (S k) (A k i) M n)
    (loc : ∀ k, windowLocal (U k) (A k) (p k)) :
    ∃ (d : ℕ) (C : ℝ), ∀ k, cutGrowth (S k) (A k false * A k true) C d := by
  obtain ⟨d,C,hC,hb⟩ := uniform_products (E := fun k => (S k).pieces)
    (fun k => actualFamily (G k) (pos k) (h k) (loc k)) (by positivity)
    [false,true] (by decide) (fun _ => innerTime)
    (fun k => convolvedFamily (G k) (pos k) (h k) (loc k))
    (fun k => convolve_average (G k) (pos k) (h k) (loc k))
  refine ⟨d,C,fun k => ⟨hC,?_⟩⟩
  intro e he
  have next : e ≤ ((⌊e⌋₊ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one e).le
  let B := fun j => siteRead (G k) (pos k) (actualPoint (h k false)) j 0 *
    siteRead (G k) (pos k) (actualPoint (h k true)) j 0
  obtain ⟨⟨V,_,ht⟩,bound⟩ := hb k e he.le ((S k).input he.le (Nat.succ_pos _) next)
    ((S k).P e) ((S k).cut.contract e he.le) (fun j => cutAt (S k) e (B j)) (by
      intro j u
      rw [read_band (S k) he]
      simp only [SeparatedFields.smoothWord,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil,mul_one]
      rfl)
  have same : (S k).P e * V = cutAt (S k) e (A k false * A k true) := by
    ext v
    apply ext_inner_left ℂ
    intro u
    have L : Continuous (fun W : OpH => ⟪u,W v⟫_ℂ) :=
      continuous_const.inner (continuous_id.clm_apply continuous_const)
    exact tendsto_nhds_unique ((L.tendsto _).comp ht)
      (actual_product (G k) (pos k) (h k false) (h k true) he u v)
  rw [← same]
  exact le_of_tendsto ht.norm (Eventually.of_forall bound)

#print axioms XuGap.EnergyUnits.products
end EnergyUnits
end XuGap
