import ChargeLimit.JointLaw.Fixed

/-! Move one selected plaquette through its whole Haar law while keeping the other five entries fixed. -/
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

def adjust (a b g : SU2) := a⁻¹ * (g*b) * a

lemma adjust_law (a b : SU2) : MeasurePreserving (adjust a b) haar haar :=
  (Haar.right_one a).comp ((measurePreserving_mul_left haar a⁻¹).comp (Haar.right_one b))

lemma Aligned.refresh (h : Aligned σ i p) (hx : x ∈ rows N)
    (g : SU2) (U : GaugeField (N*2)) :
    cluster σ (fineDisplacement x) (changeAt (marked i x) g U) =
      Function.update (cluster σ (fineDisplacement x) U) p
        (adjust (U (fineDisplacement x,0)) (square (marked i x) U) g) := by
  have hm : marked i x ∈ pivots (N*2) := Plaquettes.sites hx h.ne
  funext q
  by_cases he : q = p
  · subst q
    rw [Function.update_self,h.target hx,tree hx hm,Bulk.square_pivot hm]
    rfl
  rw [Function.update_of_ne he]
  exact h.fixed hx hm le_rfl (Or.inl he) g U

def average (p : Face) (W : Fan → ℝ) (X : Fan) :=
  ∫ g, W (Function.update X p g) ∂haar

lemma update_cont (p : Face) (X : Fan) : Continuous (fun g => Function.update X p g) :=
  (continuous_update (A:=fun _ : Face => SU2) p).comp
    ((continuous_const (y:=X)).prodMk continuous_id)

lemma Aligned.integral (h : Aligned σ i p) (hx : x ∈ rows N) (hw : Continuous W)
    (U : GaugeField (N*2)) :
    (∫ g, W (cluster σ (fineDisplacement x) (changeAt (marked i x) g U)) ∂haar) =
      average p W (cluster σ (fineDisplacement x) U) := by
  simp only [h.refresh hx]
  have hm := adjust_law (U (fineDisplacement x,0)) (square (marked i x) U)
  have hh : Continuous (fun g => W (Function.update (cluster σ (fineDisplacement x) U) p g)) :=
    hw.comp (update_cont p _)
  conv_rhs =>
    rw [average,← hm.map_eq,integral_map hm.measurable.aemeasurable hh.aestronglyMeasurable]

end ChargeLimit.JointLaw
