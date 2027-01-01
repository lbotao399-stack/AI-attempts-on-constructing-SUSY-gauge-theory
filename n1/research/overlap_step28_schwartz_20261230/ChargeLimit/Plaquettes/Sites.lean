import ChargeLimit.Plaquettes.Vacuum

/-! The full vacuum mean is invariant under coarse translations for arbitrary continuous real tests. -/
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

lemma compose (x y : Paper.Lattice N) (V : GaugeField N) :
    translateGauge (x+y) V = translateGauge y (translateGauge x V) := by
  funext e
  simp [translateGauge,add_assoc,add_comm y]

lemma identity (V : GaugeField N) : translateGauge 0 V = V := by
  funext e
  simp [translateGauge]

theorem density (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N) (U : GaugeField (N*2)) :
    Contact.density β c (translateGauge (fineDisplacement x) U) = Contact.density β c U := by
  have h := Contact.transverse_constant (fun z : Paper.Lattice N =>
    Contact.density β c (translateGauge (fineDisplacement z) U)) (by
      intro z i
      rw [add_disp,compose,shifted β hc]) x
  rwa [zero_disp,identity] at h

lemma translate_mean (β : ℝ) (hc : IsCutoff c) (x : Paper.Lattice N)
    {f : GaugeField (N*2) → ℝ} (hf : Continuous f) :
    mean β c (fun U => f (translateGauge (fineDisplacement x) U)) = mean β c f := by
  have hh := translateGauge_preserving (fineDisplacement x)
  have ht : Continuous (fun U => f U * Contact.density β c U) := hf.mul (Contact.density_continuous N β hc)
  conv_rhs =>
    rw [mean,← hh.map_eq,integral_map hh.measurable.aemeasurable ht.aestronglyMeasurable]
  simp only [mean,density β hc]

end ChargeLimit.Plaquettes
