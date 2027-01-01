import ChargeLimit.JointLaw.Padding

/-! At unmarked edges insert a constant. At marked edges the new factor can depend on the entire six-tuple. -/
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

lemma cluster_cont (σ : Equiv.Perm (Fin 4)) (x : Paper.Lattice N) : Continuous (cluster σ x) :=
  continuous_pi fun _ => (turn_cont _ _ _).comp (mirror_cont _)

lemma star_cont (x : Paper.Lattice N) : Continuous (starAt x) :=
  continuous_pi fun _ => turn_cont _ _ _

def extra (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ) (W : Fan → ℝ)
    (e : Edge (N*2)) (U : GaugeField (N*2)) :=
  if e ∈ marks N i then W (cluster σ e.1 U) else τ

lemma extra_cont (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ) (hw : Continuous W)
    (e : Edge (N*2)) : Continuous (extra σ i τ W e) := by
  unfold extra
  split_ifs
  · exact hw.comp (cluster_cont _ _)
  exact continuous_const

lemma extra_nn (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (ht : 0 ≤ τ) (hw : ∀ X, 0 ≤ W X)
    (e : Edge (N*2)) (U : GaugeField (N*2)) : 0 ≤ extra σ i τ W e U := by
  unfold extra
  split_ifs
  · exact hw _
  exact ht

lemma marked_extra (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (τ : ℝ) (W : Fan → ℝ)
    (hx : x ∈ rows N) (U : GaugeField (N*2)) :
    extra σ i τ W (marked i x) U = W (cluster σ (fineDisplacement x) U) :=
  if_pos (Finset.mem_image_of_mem _ hx)

lemma Aligned.extra_integral (h : Aligned σ i p) (hw : Continuous W)
    (hm : ∀ X, average p W X = τ) (e : Edge (N*2)) (U : GaugeField (N*2)) :
    (∫ g, extra σ i τ W e (changeAt e g U) ∂haar) = τ := by
  by_cases he : e ∈ marks N i
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
    simp only [marked_extra σ i τ W hx]
    rw [h.integral hx hw,hm]
  simp only [extra,if_neg he,integral_const,probReal_univ,one_smul]

end ChargeLimit.JointLaw
