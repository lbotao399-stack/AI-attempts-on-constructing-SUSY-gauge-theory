import LocalBounds.SmallProduct
import LocalBounds.CurveLocal

/-!
# A strict spacelike window for the two tilted trajectories

Fix the directions before taking the dyadic limit. The threshold may
depend on either direction. A quarter of free time remains after the
two centers and the contracting test are chosen.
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

variable {P : Point s} {f : TimeTest} {ξ η : ℝ → Spacetime} {i : ℕ}

theorem Compose.skew_inside (x z : Spacetime) :
    ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, |t| < 1/4 → ∀ u, siteTest i u ≠ 0 →
      x + u • z + t • basis 0 ∈ diamond x (1/3) := by
  let W := fun u : ℝ => |(u • z) 0| + ‖space (u • z)‖
  have hc : Continuous W := by unfold W;fun_prop
  have h0 : W 0 = 0 := by simp [W]
  have h₁ : ∀ᶠ u in 𝓝 (0:ℝ), W u < 1/12 :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by rw [h0];norm_num))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp h₁
  have shrink : Tendsto (fun j : ℕ => innerTime.rOut / 2^j) atTop (𝓝 (0:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=innerTime.rOut)).mul
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop)
  filter_upwards [shrink.eventually (gt_mem_nhds hδ)] with i hi
  intro t ht u hu
  have hs := timeBump_support innerTime i (show u ∈ Function.support ⇑(siteTest i) from hu)
  rw [Metric.mem_closedBall] at hs
  have hz : |(u • z) 0| + ‖space (u • z)‖ < 1/12 :=
    h (Metric.mem_ball.mpr (hs.trans_lt hi))
  have zero : space (basis 0) = 0 := by
    ext j
    change (basis 0) j.succ = 0
    simp [basis]
  change |(x + u • z + t • basis 0) 0 - x 0| +
    ‖space (x + u • z + t • basis 0) - space x‖ < 1/3
  rw [map_add,map_add,map_smul _ t,zero,smul_zero,add_zero,add_sub_cancel_left]
  have eq : (x + u • z + t • basis 0) 0 - x 0 = (u • z) 0 + t := by
    simp [basis,add_assoc]
  rw [eq]
  linarith [abs_add_le ((u • z) 0) t]

theorem Compose.skew_local (loc : F.Local g pos t) (a b : Λ)
    (sep : Apart (diamond x (1/3)) (diamond y (1/3))) (z w : Spacetime)
    {A B : ℕ → Ops D}
    (ha : ∀ i, curveRead m (F.point a) (siteTest i) (fun u => x+u • z) (A i))
    (hb : ∀ i, curveRead m (F.point b) (siteTest i) (fun u => y+u • w) (B i)) :
    ∀ᶠ i in atTop, windowPair m (F.parity a) (F.parity b) (A i) (B i) := by
  filter_upwards [skew_inside x z,skew_inside y w] with i hx hy
  intro u hu v hv
  exact curve_local g pos t F loc (diamond_open _ _) (diamond_open _ _) sep a b
    (shift_curve _ _ (ha i) _) (shift_curve _ _ (hb i) _) (hx u hu) (hy v hv)

#print axioms XuGap.Compose.skew_inside
#print axioms XuGap.Compose.skew_local
end XuGap
