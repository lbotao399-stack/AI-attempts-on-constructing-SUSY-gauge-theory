import ChargeLimit.Plaquettes.Mixed

/-! A product of local multiplicative tests is absorbed by the mixed integral. The local tests may be arbitrarily large. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}

def trial (w : SU2 → ℝ) (b : Bool) (i : Fin 4) (U : GaugeField (N*2)) :=
  ∏ x ∈ rows N, (1 + w (polygon b U (fineDisplacement x) i 0))

lemma trial_nn (hw : ∀ g, 0 ≤ w g) (b : Bool) (i : Fin 4) (U : GaugeField (N*2)) :
    0 ≤ trial w b i U :=
  Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one (hw _)

lemma trial_le (hw : ∀ g, 0 ≤ w g) (b : Bool) (hi : i ≠ 0) (U : GaugeField (N*2)) :
    trial w b i U ≤ ∏ e ∈ pivots (N*2), (1 + w (select b i e U)) := by
  refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le (included N hi)
    (fun e _ => add_nonneg zero_le_one (hw (select b i e U)))
    (fun e _ _ => le_add_of_nonneg_right (hw _)))
  rw [marks,Finset.prod_image (marked_inj N i).injOn]
  exact le_of_eq (Finset.prod_congr rfl fun x hx => by rw [at_mark b i hx])

lemma increase (hs : 0 ≤ s) (hw : ∀ g, 0 ≤ w g) (b : Bool) (hi : i ≠ 0)
    (U : GaugeField (N*2)) :
    (∏ e ∈ pivots (N*2), kernel s (square e U)) * trial w b i U ≤ mixed s w b i U := by
  refine (mul_le_mul_of_nonneg_left (trial_le hw b hi U)
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).trans ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => mul_nonneg (Real.exp_pos _).le
    (add_nonneg zero_le_one (hw _))) fun e _ => ?_
  rw [mul_add,mul_one,factor]
  exact add_le_add le_rfl (mul_le_of_le_one_left (hw _) (Gibbs.kernel_le hs _))

end ChargeLimit.Plaquettes
