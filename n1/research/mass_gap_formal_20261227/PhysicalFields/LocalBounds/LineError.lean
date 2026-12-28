import LocalBounds.CurveCut

/-!
# Cost of a change of direction

Use the same test at the same center. The dyadic reciprocal of its
width compensates the first difference of the two translated blocks.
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

def Compose.linePath (x z : Spacetime) (t : ℝ) := x+t • z

theorem Compose.line_cont (x z : Spacetime) : Continuous (linePath x z) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem Compose.site_width (i : ℕ) {t : ℝ} (ht : siteTest i t ≠ 0) :
    (2:ℝ)^i * |t| ≤ 1 := by
  have h := timeBump_support innerTime i (show t ∈ Function.support ⇑(siteTest i) from ht)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity : 0 < (2:ℝ)^i)).mp h).trans
    (by norm_num [innerTime])

def Compose.lineError (i : ℕ) (A B : Ops D) : Ops D := (2:ℂ)^i • (A-B)

include g in
theorem Compose.line_error_cost {z z' : Spacetime}
    (hA : curveRead m P (siteTest i) (linePath x z) A)
    (hB : curveRead m P (siteTest i) (linePath x z') B) :
    cutGrowth s (lineError i A B) (orbitSpeed (z-z') * P.cost) (P.order+1) := by
  let K := orbitSpeed (z-z')
  have hk : 0 ≤ K := speed_nonneg _
  refine ⟨mul_nonneg hk P.nonneg,fun e he => ?_⟩
  let G := fun w t => (m.tr e).orbit (P.block e) (linePath x w t)
  have bound (t : ℝ) (ht : siteTest i t ≠ 0) :
      (2:ℝ)^i * ‖G z t - G z' t‖ ≤ K * P.cost * (1+e)^(P.order+1) := by
    have a := skew_increment (g:=g) he (P.block e) x z z' t
    calc
      _ ≤ (2:ℝ)^i * (K * e * ‖P.block e‖ * |t|) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = (K * e * ‖P.block e‖) * ((2:ℝ)^i * |t|) := by ring
      _ ≤ (K * (1+e) * (P.cost * (1+e)^P.order)) * 1 := by
        have hn := P.nonneg
        gcongr
        · linarith
        · exact P.bound he
        · exact site_width i ht
      _ = _ := by rw [pow_succ];ring
  rw [lineError,map_smul,map_sub (cutAt s e) A B,curve_cut hA (line_cont _ _) he,curve_cut hB (line_cont _ _) he,
    ← integral_sub (curve_integrable m P _ (line_cont x z) e)
      (curve_integrable m P _ (line_cont x z') e),← integral_smul]
  have hi : Integrable (fun t => ‖siteTest i t‖ * (K * P.cost * (1+e)^(P.order+1))) :=
    (siteTest i).integrable.norm.mul_const _
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards with t
    by_cases ht : siteTest i t = 0
    · simp [ht]
    rw [← smul_sub,norm_smul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num,norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bound t ht) (norm_nonneg _)
  · rw [integral_mul_const,site_mass,one_mul]

#print axioms XuGap.Compose.line_cont
#print axioms XuGap.Compose.site_width
#print axioms XuGap.Compose.line_error_cost
end XuGap
