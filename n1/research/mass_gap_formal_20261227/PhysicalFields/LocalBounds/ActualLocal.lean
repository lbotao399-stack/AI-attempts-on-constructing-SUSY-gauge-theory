import LocalBounds.ActualPoint

/-!
# Locality of temporal convolutions for operators on the common domain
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

theorem Compose.actual_weak (h : cutGrowth s A M n) (x : Spacetime)
    (p : TimeTest) (u v : D) :
    ⟪u,(Temporal.atPoint g pos (actualPoint h) x).smear p v⟫_ℂ =
      ∫ t, p t * ⟪u,(translateOp m (x+t • basis 0) A).act v⟫_ℂ := by
  change ⟪u,(Chart.line x).smear g pos (actualPoint h) p v⟫_ℂ = _
  rw [Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  rw [actual_regular m,translate_form]
  rfl

theorem Compose.actual_commute (hA : cutGrowth s A M n) (hB : cutGrowth s B M n)
    (x y : Spacetime) (p q : TimeTest) (a b : Bool)
    (comm : ∀ t, p t ≠ 0 → ∀ u, q u ≠ 0 →
      translateOp m (x+t • basis 0) A * translateOp m (y+u • basis 0) B =
        gradePhase a b • (translateOp m (y+u • basis 0) B * translateOp m (x+t • basis 0) A)) :
    (Temporal.atPoint g pos (actualPoint hA) x).smear p *
      (Temporal.atPoint g pos (actualPoint hB) y).smear q =
      gradePhase a b • ((Temporal.atPoint g pos (actualPoint hB) y).smear q *
        (Temporal.atPoint g pos (actualPoint hA) x).smear p) := by
  let code := gradePhase a b
  have flip {U V : Module.End ℂ D} (e : U * V = code • (V * U)) :
      V * U = code • (U * V) := by
    rw [e,smul_smul,show code * code = 1 by
      cases a <;> cases b <;> simp [code,gradePhase],one_smul]
  apply time_integral_commute p code _ (time_core_pair g pos _ _ _)
    (actual_weak g pos hA x p)
  intro t ht
  apply flip
  apply time_integral_commute q code _ ⟨_,(translateOp m (x+t • basis 0) A).pair⟩
    (actual_weak g pos hB y q)
  intro u hu
  exact flip (congrArg Ops.act (comm t ht u hu))

theorem Compose.support_single {p : TimeTest} (hp : ∀ t, outerTime.rOut ≤ |t| → p t = 0)
    {t : ℝ} (ht : p t ≠ 0) : |t| < 1/4 := by
  have h : |t| < 1/8 := lt_of_not_ge (fun e => ht (hp t e))
  linarith

theorem Compose.support_double {p : TimeTest} (hp : ∀ t, outerTime.rOut ≤ |t| → p t = 0)
    {t u : ℝ} (ht : p t ≠ 0) (j : ℕ) (hu : siteTest j u ≠ 0) : |t+u| < 1/4 := by
  have h : |t| < 1/8 := lt_of_not_ge (fun e => ht (hp t e))
  have hs := timeBump_support innerTime j (show u ∈ Function.support ⇑(siteTest j) from hu)
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hs
  have hi : |u| ≤ 1/16 :=
    hs.trans (div_le_self innerTime.rOut_pos.le (one_le_pow₀ (by norm_num)))
  linarith [abs_add_le t u]

#print axioms XuGap.Compose.actual_weak
#print axioms XuGap.Compose.actual_commute
#print axioms XuGap.Compose.support_single
#print axioms XuGap.Compose.support_double
end XuGap
