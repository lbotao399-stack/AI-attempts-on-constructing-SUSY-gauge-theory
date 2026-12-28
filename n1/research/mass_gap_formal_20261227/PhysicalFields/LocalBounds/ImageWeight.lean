import LocalBounds.ActualPoint
import LocalBounds.ControlledBands

/-!
# Energy weights after a fixed transformation of bands

Partial sums converge in every weighted norm even when an isometry
moves the energy cuts, provided its dilation is finite. No separability
of the representation is required.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {V : H ≃ₗᵢ[ℂ] H} {C : ℝ}

theorem Compose.panel_weight (s : Sector D) (n j : ℕ) (u : D) :
    s.panel j (energyWeight s n u) = (1+(j:ℝ))^n • s.panel j u := by
  let f := fun i : ℕ => (1+(i:ℝ))^n • s.panel i u
  have h : HasSum f (energyWeight s n u) := (weighted_sum n s u).hasSum
  rw [← (h.mapL (s.panel j)).tsum_eq,tsum_eq_single j]
  · simp only [Function.comp_apply,f,← Complex.coe_smul,map_smul,← ContinuousLinearMap.mul_apply,
      s.panel_idem]
  · intro i hi
    simp only [Function.comp_apply,f,← Complex.coe_smul,map_smul,← ContinuousLinearMap.mul_apply,
      s.disjoint (Ne.symm hi),ContinuousLinearMap.zero_apply,smul_zero]

theorem Compose.closed_weight (s : Sector D) (n : ℕ) {u : D} {w : H} {f : ℕ → D}
    (hu : Tendsto f atTop (𝓝 u)) (hw : Tendsto (fun i => energyWeight s n (f i)) atTop (𝓝 w)) :
    w = energyWeight s n u := by
  have eq (j : ℕ) : s.panel j w = s.panel j (energyWeight s n u) := by
    rw [panel_weight]
    have a := ((s.panel j).continuous.tendsto _).comp hw
    have b := ((s.panel j).continuous.tendsto _).comp ((continuous_subtype_val.tendsto _).comp hu)
    exact tendsto_nhds_unique (a.congr fun i => panel_weight s n j (f i))
      (b.const_smul ((1+(j:ℝ))^n))
  exact tendsto_nhds_unique ((s.panels_limit w).congr fun _ => Finset.sum_congr rfl fun j _ => eq j)
    (s.panels_limit _)

theorem Compose.image_weight (h : mapsBands s V C) (hc : 0 < C)
    (realize : ∀ u : D, V u = (U u:H)) (n : ℕ) (u : D) :
    Tendsto (fun i => energyWeight s n (U (s.trunc i u))) atTop (𝓝 (energyWeight s n (U u))) := by
  have hs : Summable (fun j => energyWeight s n (U (s.part j u))) := by
    refine Summable.of_norm_bounded _ ((s.weight_sum u (n+1)).mul_left ((1+C)^(n+1))) ?_
    intro j
    have hb := h ((j:ℝ)+1) (by positivity) (s.part j u)
      (DFunLike.congr_fun (s.panel_high j le_rfl).1 (u:H))
    rw [realize] at hb
    refine (weight_cut n (by positivity) (u:=U (s.part j u)) hb).trans ?_
    rw [U.norm_map,Sector.weight,← mul_assoc,← mul_pow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) _
  have out : Tendsto (fun i => energyWeight s n (U (s.trunc i u))) atTop
      (𝓝 (∑' j, energyWeight s n (U (s.part j u)))) := by
    simp only [Sector.trunc,map_sum]
    exact hs.hasSum.tendsto_sum_nat
  rwa [← closed_weight s n ((U.continuous.tendsto _).comp (s.trunc_limit u)) out]

#print axioms XuGap.Compose.panel_weight
#print axioms XuGap.Compose.closed_weight
#print axioms XuGap.Compose.image_weight
end XuGap
