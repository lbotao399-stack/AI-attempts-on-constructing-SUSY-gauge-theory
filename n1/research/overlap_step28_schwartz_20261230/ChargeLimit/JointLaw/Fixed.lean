import ChargeLimit.JointLaw.Alignment

/-! All five remaining plaquettes are unchanged during resampling. Earlier edges preserve the entire six-tuple. -/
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

lemma Aligned.fixed (h : Aligned σ i p) (hx : x ∈ rows N) (he : e ∈ pivots (N*2))
    (ho : priority i e ≤ priority i (marked i x)) (hm : q ≠ p ∨ e ≠ marked i x)
    (g : SU2) (U : GaugeField (N*2)) :
    cluster σ (fineDisplacement x) (changeAt e g U) q = cluster σ (fineDisplacement x) U q := by
  have hr := Plaquettes.room hx
  have hd := (Plaquettes.available (y:=fineDisplacement x) (by omega)).2
  have hn : σ.symm q.val.1 ≠ σ.symm q.val.2 := σ.symm.injective.ne q.property.ne
  unfold cluster
  by_cases hs : σ.symm q.val.1 = 0
  · rw [hs]
    rw [hs] at hn
    refine front_fixed hx hn.symm he ?_ ho g U
    by_cases ht : σ.symm q.val.2 = i
    · rw [ht]
      exact Ne.symm (hm.resolve_left (not_not.mpr (h.direct hs ht)))
    exact different hd ht ho
  by_cases ht : σ.symm q.val.2 = 0
  · rw [ht,swap _ _ _ 0,swap (mirror U) _ _ 0]
    exact congrArg Inv.inv (front_fixed hx hs he (different hd (h.reverse ht) ho) ho g U)
  exact far_fixed hx ho hs ht g U

lemma Aligned.previous (h : Aligned σ i p) (hx : x ∈ rows N) (he : e ∈ pivots (N*2))
    (ho : priority i e ≤ priority i (marked i x)) (hm : e ≠ marked i x)
    (g : SU2) (U : GaugeField (N*2)) :
    cluster σ (fineDisplacement x) (changeAt e g U) = cluster σ (fineDisplacement x) U :=
  funext fun _ => h.fixed hx he ho (Or.inr hm) g U

end ChargeLimit.JointLaw
