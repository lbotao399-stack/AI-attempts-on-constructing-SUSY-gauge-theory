import ChargeLimit.Bulk.Bump

/-! A lower bound exponential in the number of links for the actual coordinate density times the unit ball volume. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
variable {E : Type} [Fintype E] {N : ℕ+} {t a d b r s J K H : ℝ}
  {f : Links E → ℝ} {u : Space E} {g : Space E → ℝ} {x : Links E} {W : LocalHaar.Window}

lemma product_mass (E : Type) [Fintype E] (hd : 0 < d) :
    Gibbs.mass (d/2) ^ Fintype.card E ≤ ∫ x, bump d x ∂law E := by
  rw [← Gibbs.cap_mass (1:Links E) (half_pos hd),cap_eq E (half_pos hd),
    ← integral_indicator_one measurableSet_ball]
  have hh : Integrable (bump d) (law E) := (bump_cont E d).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine integral_mono ((integrable_const 1).indicator measurableSet_ball) hh fun x => ?_
  by_cases hx : x ∈ ball (1:Links E) (d/2)
  · rw [indicator_of_mem hx,full hd (mem_ball.mp hx).le]
    exact le_rfl
  rw [indicator_of_notMem hx]
  exact bump_nn x d

def LocalFormula (W : LocalHaar.Window) (E : Type) [Fintype E] (J : ℝ) : Prop :=
  0 < J ∧ ∀ f : Links E → ℝ, Continuous f →
    (∀ x, f x ≠ 0 → dist x 1 ≤ W.d) →
    (∫ x, f x ∂law E) =
      J * ∫ u in closedBall (0:Space E) W.a, cosines u * f (put u)

lemma formula (W : LocalHaar.Window) (E : Type) [Fintype E] : ∃ J, LocalFormula W E J := by
  obtain ⟨J,hj,_,hh⟩ := W.law_on E
  refine ⟨J,hj,fun f hf h => ?_⟩
  simpa only [one_mul] using hh 1 f hf (by simpa only [one_mul,mem_closedBall] using h)

lemma formula_mass (h : LocalFormula W E J) :
    Gibbs.mass (W.d/2)^Fintype.card E ≤ J * volume.real (closedBall (0:Space E) W.a) := by
  have ht := bump_cont E W.d
  have hh := product_mass E W.core
  rw [h.2 _ ht (fun _ hx => (supported W.core hx).le)] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ h.1.le)
  have hc := (LocalHaar.cosines_cont E).mul (ht.comp (LocalHaar.put_cont E))
  have hi := hc.continuousOn.integrableOn_compact (μ:=volume)
    (isCompact_closedBall (0:Space E) W.a)
  refine (setIntegral_mono_on hi (integrableOn_const (measure_closedBall_lt_top.ne))
    measurableSet_closedBall (g:=fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro u hu
  exact mul_le_one₀ (LocalHaar.sandwich ((mem_closedBall_zero_iff.mp hu).trans W.small)).2
    (bump_nn _ _) (bump_le _ _)

end ChargeLimit.Bulk
