import LocalBounds.CurveLocal
import LocalBounds.LineMotion

/-!
# Finite energy compression of a weak curve read and orbit increments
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

theorem Compose.curve_integrable (m : Motion s) (P : Point s) (f : TimeTest)
    (hc : Continuous ξ) (e : ℝ) :
    Integrable (fun t => f t • (m.tr e).orbit (P.block e) (ξ t)) :=
  smear_integrable volume f (((m.tr e).differentiable _).continuous.comp hc)
    (fun _ => (m.tr e).bound _ _)

theorem Compose.curve_cut (ha : curveRead m P f ξ A) (hc : Continuous ξ) (he : 0 < e) :
    cutAt s e A = ∫ t, f t • (m.tr e).orbit (P.block e) (ξ t) := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [word_matrix s he,ha]
  let L : (OpH) →L[ℂ] ℂ := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ H v)
  change _ = L (∫ t, f t • (m.tr e).orbit (P.block e) (ξ t))
  rw [← L.integral_comp_comm (curve_integrable m P f hc e)]
  apply integral_congr_ae
  filter_upwards with t
  rw [map_smul]
  have k := Chart.spacetime.orbit m P.regular he u v (ξ t)
  rw [P.regular_block] at k
  exact congrArg (fun z => f t * z) k.symm

theorem Compose.curve_growth (ha : curveRead m P (siteTest i) ξ A) (hc : Continuous ξ) :
    cutGrowth s A P.cost P.order := by
  refine ⟨P.nonneg,fun e he => ?_⟩
  rw [curve_cut ha hc he]
  have hi : Integrable (fun t => ‖siteTest i t‖ * (P.cost * (1+e)^P.order)) :=
    (siteTest i).integrable.norm.mul_const _
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (((m.tr e).bound _ _).trans (P.bound he)) (norm_nonneg _)
  · rw [integral_mul_const,site_mass,one_mul]

def Compose.orbitSpeed (w : Spacetime) := 2 * ∑ i, ‖vectorWeights w i‖

theorem Compose.speed_nonneg (w : Spacetime) : 0 ≤ orbitSpeed w := by
  unfold orbitSpeed; positivity

include g in
theorem Compose.orbit_increment (he : 0 < e) (T : OpH) (w : Spacetime) (t : ℝ) :
    ‖(m.tr e).orbit T (t • w) - T‖ ≤ orbitSpeed w * e * ‖T‖ * |t| := by
  let G := fun r : ℝ => (m.tr e).orbit T (r • w)
  let G' := fun r : ℝ => partialSum g he.le (vectorWeights w) (G r)
  have b (r : ℝ) : ‖G' r‖ ≤ orbitSpeed w * e * ‖T‖ := by
    have a : ‖G' r‖ ≤ orbitSpeed w * e * ‖G r‖ :=
      (partial_cost (T:=1) g he (fun i => Commute.one_left _) le_rfl (G r)).1
    exact a.trans (mul_le_mul_of_nonneg_left ((m.tr e).bound _ _)
      (mul_nonneg (speed_nonneg _) he.le))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=G) (f':=G')
    (fun r _ => (vector_orbit g he T w r).hasDerivWithinAt) (fun r _ => b r)
    (convex_univ (𝕜:=ℝ)) (mem_univ (0:ℝ)) (mem_univ t)
  simpa only [G,zero_smul,Translations.origin,sub_zero,Real.norm_eq_abs] using h

include g in
theorem Compose.skew_increment (he : 0 < e) (T : OpH) (x a b : Spacetime) (t : ℝ) :
    ‖(m.tr e).orbit T (x + t • a) - (m.tr e).orbit T (x + t • b)‖ ≤
      orbitSpeed (a-b) * e * ‖T‖ * |t| := by
  let y := x + t • b
  have eq : (m.tr e).orbit T (x+t • a) =
      (m.tr e).orbit ((m.tr e).orbit T (t • (a-b))) y := by
    rw [show x+t • a = y+t • (a-b) by unfold y;rw [smul_sub];abel]
    simp only [Translations.orbit,Translations.mulL,Translations.mulR,mul_assoc]
  rw [eq]
  change ‖moveOperator (m.tr e) y _ - moveOperator (m.tr e) y T‖ ≤ _
  rw [← map_sub]
  exact ((m.tr e).bound _ y).trans (orbit_increment (g:=g) he T (a-b) t)

#print axioms XuGap.Compose.curve_integrable
#print axioms XuGap.Compose.curve_cut
#print axioms XuGap.Compose.curve_growth
#print axioms XuGap.Compose.speed_nonneg
#print axioms XuGap.Compose.orbit_increment
#print axioms XuGap.Compose.skew_increment
end XuGap
