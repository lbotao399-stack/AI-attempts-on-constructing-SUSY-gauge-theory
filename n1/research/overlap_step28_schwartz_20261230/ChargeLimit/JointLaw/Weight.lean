import ChargeLimit.JointLaw.Product

/-! Dominate the tested physical density by the reflected Haar product, paying the original Wilson prefactor only once. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

open Plaquettes (pre pre_pos)

lemma rotated (K : Force.Collar c) (hb : 0 < β)
    (σ : Equiv.Perm (Fin 4)) (a : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    Contact.density β c U ≤ pre K N β *
      ∏ e ∈ pivots (N*2), Gibbs.kernel (β/2) (square e (reframe σ a U)) := by
  refine (Minor.density_le β K.valid U).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Bulk.discard (reframe σ a U) (by positivity : 0 ≤ β/2)) (pre_pos _ _ _).le)
  rw [← Plaquettes.gaussian_action,reframe_action,Laplace.weight_eq β K.valid,pre,Bulk.fieldFactor,
    mul_right_comm (Real.exp _),← Real.exp_add]
  have he : β*((faces N).card - action U) = β*(faces N).card + -β*action U := by ring
  rw [he,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => K.valid.nonneg _) (fun _ _ => K.value _)) (Real.exp_pos _).le

def trial (σ : Equiv.Perm (Fin 4)) (W : Fan → ℝ) (U : GaugeField (N*2)) :=
  ∏ x ∈ rows N, (1 + W (cluster σ (fineDisplacement x) U))

lemma trial_nn (σ : Equiv.Perm (Fin 4)) (hw : ∀ X, 0 ≤ W X) (U : GaugeField (N*2)) :
    0 ≤ trial σ W U :=
  Finset.prod_nonneg fun _ _ => add_nonneg zero_le_one (hw _)

lemma trial_le (σ : Equiv.Perm (Fin 4)) (hi : i ≠ 0) (ht : 0 ≤ τ)
    (hw : ∀ X, 0 ≤ W X) (U : GaugeField (N*2)) :
    trial σ W U ≤ ∏ e ∈ pivots (N*2), (1 + extra σ i τ W e U) := by
  refine le_trans ?_ (Finset.prod_le_prod_of_subset_of_one_le (Plaquettes.included N hi)
    (fun e _ => add_nonneg zero_le_one (extra_nn σ i ht hw e U))
    (fun e _ _ => le_add_of_nonneg_right (extra_nn σ i ht hw e U)))
  rw [marks,Finset.prod_image (Plaquettes.marked_inj N i).injOn]
  exact le_of_eq (Finset.prod_congr rfl fun x hx => by rw [marked_extra _ _ _ _ hx])

end ChargeLimit.JointLaw
