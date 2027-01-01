import ChargeLimit.JointLaw.Far

/-! Choose the reflected axis to isolate any one of the six positive orientations. -/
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

structure Aligned (σ : Equiv.Perm (Fin 4)) (i : Fin 4) (p : Face) : Prop where
  start : σ 0 = p.val.1
  stop : σ i = p.val.2

lemma Aligned.ne (h : Aligned σ i p) : i ≠ 0 := by
  intro hi
  exact p.property.ne (h.start.symm.trans (hi ▸ h.stop))

lemma align (p : Face) : ∃ σ i, Aligned σ i p := by
  let σ := Equiv.swap (0:Fin 4) p.val.1
  exact ⟨σ,σ.symm p.val.2,Equiv.swap_apply_left _ _,σ.apply_symm_apply _⟩

lemma Aligned.direct (h : Aligned σ i p) (hs : σ.symm q.val.1 = 0)
    (ht : σ.symm q.val.2 = i) : q = p := by
  exact Subtype.ext (Prod.ext ((σ.symm_apply_eq.mp hs).trans h.start)
    ((σ.symm_apply_eq.mp ht).trans h.stop))

lemma Aligned.reverse (h : Aligned σ i p) (hs : σ.symm q.val.2 = 0) :
    σ.symm q.val.1 ≠ i := by
  intro ht
  have hq := q.property
  rw [(σ.symm_apply_eq.mp ht).trans h.stop,(σ.symm_apply_eq.mp hs).trans h.start] at hq
  exact p.property.not_ge hq.le

lemma Aligned.target (h : Aligned σ i p) (hx : x ∈ rows N) (U : GaugeField (N*2)) :
    cluster σ (fineDisplacement x) U p =
      (U (fineDisplacement x,0))⁻¹ * square (marked i x) U * U (fineDisplacement x,0) := by
  rw [cluster,← h.start,← h.stop,σ.symm_apply_apply,σ.symm_apply_apply,front_square hx h.ne]

end ChargeLimit.JointLaw
