import ChargeLimit.HarvestEntry
import ChargeLimit.HarvestCount

/-! Uniform weighted absolute row bounds for the true mixed Hessian and arbitrary subfamilies of coarse links. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
variable {k n : ℕ}

theorem Setup.rows (T : Setup c) (k : ℕ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ ∀ d : Coarse N,
        ∑ e, (steps (cross N d) (cross N e):ℝ)^k * |entry β c d e| ≤ B := by
  obtain ⟨C,hC,h⟩ := T.entries (4+k)
  obtain ⟨D,hD,hd⟩ := summable_rows T.L k
  refine ⟨C,12 * 2^k + D,hC,by positivity,?_⟩
  intro N β hb
  obtain ⟨hβ,_,he⟩ := h hb
  refine ⟨hβ,?_⟩
  intro d
  have hh := add_le_add (crude_row (F:=fun e => entry β c d e -
    reference T.r β d e) (k:=k) (he d) d) (hd (T.region hβ) d)
  rw [← Finset.sum_add_distrib] at hh
  refine le_trans (Finset.sum_le_sum ?_) hh
  intro e _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sub_add_cancel] using abs_add_le (entry β c d e - reference T.r β d e)
    (reference T.r β d e)

theorem Setup.subrows (T : Setup c) (k : ℕ) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ ∀ (d : Coarse N) {E : Type} [Fintype E] (e : E ↪ Coarse N),
        ∑ i, (steps (cross N d) (cross N (e i)):ℝ)^k * |entry β c d (e i)| ≤ B := by
  obtain ⟨C,B,hC,hB,h⟩ := T.rows k
  refine ⟨C,B,hC,hB,?_⟩
  intro N β hb
  refine ⟨(h hb).1,?_⟩
  intro d E _ e
  apply le_trans _ ((h hb).2 d)
  let f := fun z => (steps (cross N d) (cross N z):ℝ)^k * |entry β c d z|
  change ∑ i, f (e i) ≤ ∑ z, f z
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
    unfold f
    positivity

end ChargeLimit.BoxLaw
