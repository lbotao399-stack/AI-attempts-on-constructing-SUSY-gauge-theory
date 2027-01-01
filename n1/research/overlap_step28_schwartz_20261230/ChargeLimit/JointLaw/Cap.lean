import ChargeLimit.JointLaw.Coordinates

/-! On a closed cap the three color coordinates control the full matrix, with a constant independent of the comparison point. -/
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
open Plaquette (component)
open Plaquettes (deviation width spike)
variable {g h : SU2} {v : Fin 3 → ℝ}

def cap := {g : SU2 | chord g ≤ 1/2}

lemma cap_compact : IsCompact cap :=
  (isClosed_le Gibbs.continuous_chord continuous_const).isCompact

lemma cap_one : (1:SU2) ∈ cap := by
  change chord 1 ≤ 1/2
  norm_num [chord]

lemma scalar_bound (hg : g ∈ cap) (hh : h ∈ cap) :
    |scalar g - scalar h| ≤ ‖g.val - h.val‖/2 := by
  change chord g ≤ 1/2 at hg
  change chord h ≤ 1/2 at hh
  have h₁ : |chord h - chord g| ≤ ‖g.val - h.val‖ := by
    rw [norm_sub_rev]
    simpa only [sub_sub_sub_cancel_right,chord] using
      abs_norm_sub_norm_le (h.val - 1) (g.val - 1)
  have h₂ : scalar g - scalar h = (chord h - chord g)*(chord h + chord g)/2 := by
    linarith only [scalar_eq g,scalar_eq h]
  rw [h₂,abs_div,abs_mul,abs_of_nonneg (show 0 ≤ chord h + chord g from
    add_nonneg (norm_nonneg _) (norm_nonneg _)),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hh,hg])).trans h₁) (by norm_num)

lemma cap_bound (hg : g ∈ cap) (hh : h ∈ cap) :
    deviation h g ≤ 2 * loss (component h) g := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (scalar_bound hg hh) 2
  rw [sq_abs,div_pow,← deviation] at hs
  linarith only [hs,distance_eq g h,loss_nn (component h) g]

lemma loss_triangle (g h : SU2) (v : Fin 3 → ℝ) :
    loss (component h) g ≤ 2*(loss v g + loss v h) := by
  simp only [loss,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (component g i + component h i - 2*v i)]

theorem closest (v : Fin 3 → ℝ) :
    ∃ h ∈ cap, ∀ g ∈ cap, deviation h g ≤ 8 * loss v g := by
  obtain ⟨h,hh,hm⟩ := cap_compact.exists_isMinOn ⟨1,cap_one⟩ (loss_cont v).continuousOn
  refine ⟨h,hh,fun g hg => ?_⟩
  have he : loss v h ≤ loss v g := hm hg
  linarith only [cap_bound hg hh,loss_triangle g h v,he]

end ChargeLimit.JointLaw
