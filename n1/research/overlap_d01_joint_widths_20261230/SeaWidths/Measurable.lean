import SeaWidths.Cross

/-! Borel dependence in both row slots. Dependence on the gauge field at fixed rows can involve height collisions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaWidths

set_option maxHeartbeats 380000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem pair_rows (A : Op n) :
    Continuous (fun x : Row n × Row n => pairing A x.1 x.2) := by
  simp only [pairing,Matrix.mulVec,dotProduct]
  apply continuous_finset_sum
  intro i _
  apply ((continuous_apply i).comp continuous_fst).mul
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul ((continuous_apply j).comp continuous_snd).star

omit [NeZero n] in
theorem line_rows (A : Op n) :
    Continuous (fun x : Row n × Row n => line A x.1 x.2) := by
  simp only [line,Matrix.mulVec,dotProduct]
  apply continuous_finset_sum
  intro i _
  apply ((continuous_apply i).comp continuous_fst).mul
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul ((continuous_apply j).comp continuous_snd)

theorem variation_rows (U : Config n) (A : Op n) :
    Continuous (fun x : Row n × Row n => variation U A x.1 x.2) := by
  unfold variation piece
  apply continuous_finset_sum
  intro c _
  exact (line_rows (ActualD01SpectralProjection.heightProjection U c * A)).norm

theorem compose_rows {X Y R : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [OpensMeasurableSpace Y]
    [MeasurableSpace R] [TopologicalSpace R] [TopologicalSpace.PseudoMetrizableSpace R] [BorelSpace R]
    (op : Y × Y → X → R) (hc : ∀ x, Continuous (fun y => op y x))
    (hm : ∀ y, Measurable (op y)) {f w : X → Y} (hf : Measurable f) (hw : Measurable w) :
    Measurable (fun x => op (f x, w x) x) :=
  (measurable_uncurry_of_continuous_of_measurable (u:=op) hc hm).comp
    ((hf.prodMk hw).prodMk measurable_id)

variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}

include hs in
theorem weight_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (weight s f w) := by
  let op (x : Row s.reference.geometry.n × Row s.reference.geometry.n) (U : Field s) :=
    (sea s U : ℂ) * pairing (center U s.mass) x.1 x.2
  refine compose_rows op ?_ ?_ hf hw
  · intro U
    unfold op
    exact continuous_const.mul (pair_rows (center U s.mass))
  · intro x
    exact (weight_cont (s:=s) (f:=fun _ => x.1) (w:=fun _ => x.2)
      hs continuous_const continuous_const).measurable

include hs in
theorem price_meas (hf : Measurable f) :
    Measurable (fun U => sea s U * power U s.mass (f U)) := by
  have hm := Complex.continuous_re.measurable.comp (weight_meas hs hf hf)
  simpa only [Function.comp_def,weight,Complex.re_ofReal_mul,price_pair] using hm

include hs in
theorem variation_meas (hf : Measurable f) (hw : Measurable w) :
    Measurable (fun U => sea s U * variation U (center U s.mass) (f U) (w U)) := by
  let op (x : Row s.reference.geometry.n × Row s.reference.geometry.n) (U : Field s) :=
    sea s U * variation U (center U s.mass) x.1 x.2
  refine compose_rows op ?_ ?_ hf hw
  · intro U
    unfold op
    exact continuous_const.mul (variation_rows U (center U s.mass))
  · intro x
    exact (sea_lsc s (p:=fun U => variation U (center U s.mass) x.1 x.2) hs
      (fun _ _ => variation_nonneg _ _ _ _)
      (fun _ h => variation_at (f:=fun _ => x.1) (g:=fun _ => x.2) h (center_at h)
        continuousAt_const continuousAt_const)).measurable

#print axioms XuGap.SeaWidths.pair_rows
#print axioms XuGap.SeaWidths.line_rows
#print axioms XuGap.SeaWidths.variation_rows
#print axioms XuGap.SeaWidths.compose_rows
#print axioms XuGap.SeaWidths.weight_meas
#print axioms XuGap.SeaWidths.price_meas
#print axioms XuGap.SeaWidths.variation_meas

end XuGap.SeaWidths
