import LocalBounds.ImageWeight
import LocalBounds.CurveLocal

/-!
# Boosting a weak curve read

The original covariance law concerns an unregularized point form on
the common domain. Weighted convergence transfers it to the regular
representative inside the line integral.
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

theorem Compose.regular_table (m : Motion s) (P : Point s) (u v : D) :
    P.regular.form u v =
      ⟪energyWeight s (P.order+3) u,tableValue m P 0 (energyWeight s (P.order+3) v)⟫_ℂ := by
  refine tendsto_nhds_unique (P.partial_limit u v)
    (((weight_limit (P.order+3) s u).inner (𝕜:=ℂ)
      (((tableValue m P 0).continuous.tendsto _).comp (weight_limit (P.order+3) s v))).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with i hi
  have h : 0 < (i:ℝ) := by exact_mod_cast hi
  exact table_on_band m P h (u:=s.trunc i u) (v:=s.trunc i v)
    (by rw [s.trunc_cut hi];exact s.cut.core_fixed h.le u)
    (by rw [s.trunc_cut hi];exact s.cut.core_fixed h.le v)

theorem Compose.regular_image (m : Motion s) (P : Point s) (h : mapsBands s V C) (hc : 0 < C)
    (realize : ∀ u : D, V u = (U u:H)) (c : ℂ)
    (wt : ∀ u v : D, P.form u v = c * P.form (U u) (U v)) (u v : D) :
    P.regular.form u v = c * P.regular.form (U u) (U v) := by
  rw [regular_table m P (U u)]
  refine tendsto_nhds_unique (P.partial_limit u v) ((((image_weight h hc realize (P.order+3) u).inner
    (𝕜:=ℂ) (((tableValue m P 0).continuous.tendsto _).comp
      (image_weight h hc realize (P.order+3) v))).const_mul c).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with i hi
  have d : 0 < (i:ℝ) := by exact_mod_cast hi
  have fixed (z : D) : s.P (C*i) (U (s.trunc i z)) = (U (s.trunc i z):H) := by
    rw [← realize]
    exact h _ d (s.trunc i z) (by rw [s.trunc_cut hi];exact s.cut.core_fixed d.le z)
  rw [wt (s.trunc i u)]
  exact congrArg (fun z => c*z) (table_on_band m P (mul_pos hc d) (fixed u) (fixed v))

theorem Compose.image_curve {P : Point s} {ξ : ℝ → Spacetime} {f : TimeTest}
    (h : mapsBands s V C) (hc : 0 < C) (realize : ∀ u : D, V u = (U u:H))
    (L : Spacetime → Spacetime) (motion : ∀ x u, m.U x (V u) = V (m.U (L x) u))
    (c : ℂ) (wt : ∀ u v : D, P.form u v = c * P.form (U u) (U v))
    (ha : curveRead m P f ξ A) :
    curveRead m P f (fun r => L (ξ r)) (c • pullOp U A) := by
  intro u v
  have step (x : Spacetime) (y : D) : U (m.move (L x) y) = m.move x (U y) := by
    apply Subtype.ext
    rw [← realize]
    change V (m.U (L x) y) = m.U x (U y)
    rw [← motion,realize]
  change ⟪u,c • (pullOp U A).act v⟫_ℂ = _
  rw [inner_smul_right,pull_form,ha,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with r
  rw [regular_image m P h hc realize c wt (m.move (L (ξ r)) u),step,step,mul_left_comm]

#print axioms XuGap.Compose.regular_table
#print axioms XuGap.Compose.regular_image
#print axioms XuGap.Compose.image_curve
end XuGap
