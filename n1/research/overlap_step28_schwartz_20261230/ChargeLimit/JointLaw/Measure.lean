import ChargeLimit.JointLaw.Mirror

/-! Inversion and the permutation of edge coordinates preserve the original product Haar measure. -/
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

lemma inversion : MeasurePreserving Inv.inv haar haar := by
  letI : haar.IsMulRightInvariant := ⟨fun g => (Haar.right_one g).map_eq⟩
  letI : IsProbabilityMeasure haar.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  letI : haar.inv.IsHaarMeasure := ⟨⟩
  refine ⟨measurable_inv,?_⟩
  rw [← Measure.inv_def]
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma invert_law (i : Fin 4) : MeasurePreserving (invert i) haar haar := by
  unfold invert
  by_cases h : i = 0
  · simp only [h,if_true]
    exact inversion
  simp only [h,if_false]
  exact MeasurePreserving.id _

lemma mirror_law (N : ℕ+) :
    MeasurePreserving (mirror (N:=N)) (gaugeMeasure N) (gaugeMeasure N) := by
  let o := Function.Involutive.toPerm _ (involutive N)
  have hp : MeasurePreserving (fun V : GaugeField N => fun e => V (edge e))
      (gaugeMeasure N) (gaugeMeasure N) := by
    convert measurePreserving_piCongrLeft (α:=fun _ : Edge N => SU2)
      (fun _ => haar) o.symm using 1
    · funext V e
      rw [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
      simp
      rfl
    all_goals rfl
  have ht := measurePreserving_pi (fun _ : Edge N => haar) (fun _ => haar)
    (f:=fun e => invert e.2) fun _ => invert_law _
  exact ht.comp hp

lemma mirror_cont (N : ℕ+) : Continuous (mirror (N:=N)) := by
  apply continuous_pi
  intro e
  unfold mirror invert
  split_ifs
  · exact (continuous_apply _).inv
  exact continuous_apply _

end ChargeLimit.JointLaw
