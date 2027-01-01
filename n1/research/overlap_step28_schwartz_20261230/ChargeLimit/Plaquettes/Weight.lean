import ChargeLimit.Plaquettes.Reindex

/-! Rotate only the pure upper bound. The physical fermion density and all antiperiodic signs remain in the original frame. -/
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
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}

lemma gaussian_action (U : GaugeField (N*2)) (β : ℝ) :
    Real.exp (-β * action U) =
      ∏ p ∈ faces N, kernel (β/2) (loop p U) := by
  rw [action,Finset.mul_sum,Real.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Gibbs.kernel,← Force.energy_eq]
  congr 1
  ring

def pre (K : Force.Collar c) (N : ℕ+) (β : ℝ) :=
  Bulk.fieldFactor N β * K.C^(faces N).card

lemma pre_pos (K : Force.Collar c) (N : ℕ+) (β : ℝ) : 0 < pre K N β :=
  mul_pos (Bulk.factor_pos N β) (pow_pos K.pos _)

lemma rotated (K : Force.Collar c) (hb : 0 < β)
    (σ : Equiv.Perm (Fin 4)) (a : Paper.Lattice (N*2)) (U : GaugeField (N*2)) :
    Contact.density β c U ≤ pre K N β *
      ∏ e ∈ pivots (N*2), kernel (β/2) (square e (frame σ a U)) := by
  refine (Minor.density_le β K.valid U).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Bulk.discard (frame σ a U) (by positivity : 0 ≤ β/2)) (pre_pos _ _ _).le)
  rw [← gaussian_action,frame_action,Laplace.weight_eq β K.valid,pre,Bulk.fieldFactor,
    mul_right_comm (Real.exp _),← Real.exp_add]
  have he : β*((faces N).card - action U) = β*(faces N).card + -β*action U := by ring
  rw [he,← Finset.prod_const]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => K.valid.nonneg _) (fun _ _ => K.value _)) (Real.exp_pos _).le

end ChargeLimit.Plaquettes
