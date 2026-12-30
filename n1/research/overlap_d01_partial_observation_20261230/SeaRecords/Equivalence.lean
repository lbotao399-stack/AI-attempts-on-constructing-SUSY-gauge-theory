import SeaRecords.Recorded

/-! The quadratic criterion and the no-loss criterion use the charged joint variation, including its original normalization. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {m l : MeasurableSpace (Field s × ℝ)}

include hs in
theorem real_mass (hf : Controlled s f A) (hw : Controlled s w B) :
    (variation s f w).real Set.univ = readTV s f w := by
  have hn := (best_nonneg s f w (full s)).trans (best_le hs hf hw le_rfl)
  rw [Measure.real,law_mass hs hf hw,ENNReal.toReal_ofReal hn]

include hs in
theorem loss_scatter (hf : Controlled s f A) (hw : Controlled s w B) (hm : m ≤ full s) :
    readTV s f w - best s f w m ≤ scatter s f w m ∧
      scatter s f w m ≤ 2 * (readTV s f w - best s f w m) := by
  haveI := finite hs hf hw
  rw [← real_mass hs hf hw]
  exact variance_bounds hm (direction_int hs hf hw) (direction_norm s f w)

include hs in
theorem scatter_zero (hf : Controlled s f A) (hw : Controlled s w B) (hm : m ≤ full s) :
    scatter s f w m = 0 ↔
      direction s f w =ᵐ[variation s f w] mean (variation s f w) m (direction s f w) := by
  haveI := finite hs hf hw
  have hz := direction_int hs hf hw
  have hd := mean_disk hm hz (direction_norm s f w)
  let t := mean (variation s f w) m (direction s f w)
  have h : Integrable (fun p => ‖direction s f w p - t p‖ ^ 2) (variation s f w) := by
    refine (integrable_const (4:ℝ)).mono' ((hz.1.sub (mean_int _ m _).1).norm.pow 2) ?_
    filter_upwards [hd] with p hp
    change ‖‖direction s f w p - t p‖ ^ 2‖ ≤ 4
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have hb : ‖direction s f w p - t p‖ ≤ 1 + 1 :=
      (norm_sub_le _ _).trans (add_le_add (direction_norm _ _ _ _).le hp)
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by norm_num)
  rw [scatter,error,integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) h]
  simp only [Filter.EventuallyEq, Pi.zero_apply,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]
  rfl

include hs in
theorem no_loss (hf : Controlled s f A) (hw : Controlled s w B) (hm : m ≤ full s) :
    best s f w m = readTV s f w ↔
      direction s f w =ᵐ[variation s f w] mean (variation s f w) m (direction s f w) := by
  rw [← scatter_zero hs hf hw hm]
  obtain ⟨l,u⟩ := loss_scatter hs hf hw hm
  have h := best_le hs hf hw hm
  constructor <;> intro eq <;> linarith

include hs in
theorem scatter_chain (hf : Controlled s f A) (hw : Controlled s w B)
    (hl : l ≤ full s) (hm : m ≤ l) :
    scatter s f w m = scatter s f w l +
      error (variation s f w) (mean (variation s f w) l (direction s f w))
        (mean (variation s f w) m (direction s f w)) := by
  haveI := finite hs hf hw
  exact chain_gain hl hm (direction_int hs hf hw) (direction_norm s f w)

#print axioms XuGap.SeaRecords.real_mass
#print axioms XuGap.SeaRecords.loss_scatter
#print axioms XuGap.SeaRecords.scatter_zero
#print axioms XuGap.SeaRecords.no_loss
#print axioms XuGap.SeaRecords.scatter_chain

end XuGap.SeaRecords
