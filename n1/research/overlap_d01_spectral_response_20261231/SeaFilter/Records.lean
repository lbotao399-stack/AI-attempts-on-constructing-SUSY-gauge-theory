import SeaFilter.Pair

/-! Any sub-sigma-algebra of the endpoint and height gives exactly the corresponding sign prediction problem. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFilter

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable (x : Site s.reference.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {m : MeasurableSpace (SU2 × ℝ)} (hm : m ≤ Prod.instMeasurableSpace)

def record (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (i : Fin 4)
    (m : MeasurableSpace (SU2 × ℝ)) :=
  MeasurableSpace.comap (jointReport (s:=s) (.edge x i)) m

def outgoing (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (i l : Fin 4)
    (b : Fin 3) := readRow s (advance x i,otherSpin i l,b)

def mateAt (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (l : Fin 4)
    (a : Fin 3) := pairedFamily s (readRow s (x,l,a))

def recovered (s : ActualU1ResidualStage) (x : Site s.reference.geometry.n) (i l : Fin 4)
    (a b : Fin 3) (m : MeasurableSpace (SU2 × ℝ)) :=
  best s (outgoing s x i l b) (mateAt s x l a) (record s x i m)

theorem lift_meas {q : Test} (hq : Measurable[m] q) :
    Measurable[record s x i m] (q ∘ jointReport (.edge x i)) :=
  hq.comp (Measurable.of_comap_le le_rfl)

include hm in
theorem record_le : record s x i m ≤ full s :=
  (MeasurableSpace.comap_mono hm).trans (reports_le (.edge x i))

include hs hm

theorem reduced_norm {q : Test} (hq : Measurable[m] q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖value s (outgoing s x i l b) (mateAt s x l a) (q ∘ jointReport (.edge x i))‖ =
      ‖evaluate s a b q‖ := by
  rw [← joint_formula hs x i l a b (hq.mono hm le_rfl) bq,norm_neg,norm_mul,
    coefficient_unit,one_mul]
  rfl

theorem reduced_best :
    recovered s x i l a b m = visible (productLaw s a b) m (polarity a b) := by
  haveI := product_finite hs a b
  have hi := polarity_int hs a b
  have opt : IsGreatest
      (magnitudes s (outgoing s x i l b) (mateAt s x l a) (record s x i m))
      (recovered s x i l a b m) :=
    restricted_optimum hs (read_control _) (paired_control (read_control _))
      (record_le x i hm)
  apply le_antisymm
  · obtain ⟨q,hq,bq,e⟩ := opt.1
    unfold record at hq
    obtain ⟨v,hv,bv,rfl⟩ := @bounded_factor _ _ m _ _ hq bq
    rw [← e,reduced_norm hs x i l a b hm hv bv]
    exact upper hm hi hv bv
  · have hp := phase_meas (productLaw s a b) m (polarity a b)
    have bp := fun z => (phase_unit (productLaw s a b) m (polarity a b) z).le
    refine opt.2 ⟨_,lift_meas x i hp,fun _ => bp _,?_⟩
    rw [reduced_norm hs x i l a b hm hp bp,evaluate,attain hm hi,Complex.norm_real,
      Real.norm_of_nonneg (visible_nonneg _ _ _)]

#print axioms XuGap.SeaFilter.record
#print axioms XuGap.SeaFilter.outgoing
#print axioms XuGap.SeaFilter.mateAt
#print axioms XuGap.SeaFilter.recovered
#print axioms XuGap.SeaFilter.lift_meas
#print axioms XuGap.SeaFilter.record_le
#print axioms XuGap.SeaFilter.reduced_norm
#print axioms XuGap.SeaFilter.reduced_best

end XuGap.SeaFilter
