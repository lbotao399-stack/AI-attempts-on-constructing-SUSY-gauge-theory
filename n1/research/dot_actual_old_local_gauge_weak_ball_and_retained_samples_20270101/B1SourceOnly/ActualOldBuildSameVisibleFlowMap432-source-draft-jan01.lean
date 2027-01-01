import ActualOldBuildSameLevelFlowMap432
import ActualOldVisibleRetainedPhysicalGrade432

/-! Same chosen original released chart columns, using only retained physical
sample tests. The proof-only equivariant representative is used for filtration
and native comparison; it is NOT used as the map that is built, nor does it
change the original pure numerical fit. -/
noncomputable section
open Filter Topology Set
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap OrderedIndex ReadingFit WeightTurn
namespace ActualOldVisiblePhysical432

open LevelFlow

theorem actualVisible_pure_column {d : ℕ} (C : Chart d)
    (h : VisibleFlow.Works C) :
    ∃ U : Chart d, U.good ∧ ∀ v, PureWeight d v → C.column v = U.column v := by
  obtain ⟨U,g,hStamp,hRef,hRoute,hMatch⟩ := VisibleFlow.representative C h
  refine ⟨U,g,fun v hv => ?_⟩
  have hC : C.meets v (C.coefficients v) :=
    (VisibleFlow.solve C h.1 hv _).mpr rfl
  have hCU : C.coefficients v = U.coefficients v :=
    (U.identify g hv _).mp ((hMatch v hv _).mp hC)
  change emit C.stamp d (C.coefficients v) = emit U.stamp d (U.coefficients v)
  rw [hStamp,hCU]

variable {tr : Trajectory}
variable (s : Region) (C : ∀ d i N, s d i N → Chart d)

theorem actualVisible_originalColumnsPriced
    (hTest : ∀ d i N (h : s d i N), VisibleFlow.chartTest (C d i N h))
    (hCost : ∀ d v, PureWeight d v → ∀ γ l, ∀ ε > 0, ∃ B : ℝ,
      ∀ i N (h : s d i N), ‖coeff l ((C d i N h).column v γ)‖ ≤
        B * tr.a N ^ (-ε-((d:ℝ)-2*γ.length-wordWeight l)/2)) :
    Priced tr s (actualOldPhysicalChartColumns432 s C) := by
  intro d v hv
  constructor
  · intro i N hs γ
    rw [actualOldPhysicalChartColumns_at432 s C d i N hs v]
    obtain ⟨U,g,hEq⟩ := actualVisible_pure_column (C d i N hs)
      ((VisibleFlow.chart_iff _).mp (hTest d i N hs))
    rw [hEq v hv]
    exact U.filtered g hv.mem γ
  · intro γ l ε he
    obtain ⟨B,hB⟩ := hCost d v hv γ l ε he
    refine ⟨B,fun i N hs => ?_⟩
    rw [actualOldPhysicalChartColumns_at432 s C d i N hs v]
    exact hB i N hs

theorem actualBuildSameVisibleFlowMap432
    (B : Label →ₗ[ℂ] Raw) (hB : Lift B) (hRelease : Release s)
    (hTest : ∀ d i N (h : s d i N), VisibleFlow.chartTest (C d i N h))
    (hCost : ∀ d v, PureWeight d v → ∀ γ l, ∀ ε > 0, ∃ D : ℝ,
      ∀ i N (h : s d i N), ‖coeff l ((C d i N h).column v γ)‖ ≤
        D * tr.a N ^ (-ε-((d:ℝ)-2*γ.length-wordWeight l)/2)) :
    ∃ R : Renormalization tr,
      fam R = combine (switched s (actualOldPhysicalChartColumns432 s C) B) ∧
      VisibleFlow.Checked R := by
  obtain ⟨R,hR,_⟩ := WeightTurn.build
    (actualVisible_originalColumnsPriced (tr:=tr) s C hTest hCost) hB
  refine ⟨R,hR,?_⟩
  intro d
  filter_upwards [hRelease d] with i hi
  filter_upwards [hi] with N h
  let W := C d i N h
  have hWorks : VisibleFlow.Works W := (VisibleFlow.chart_iff _).mp (hTest d i N h)
  refine ⟨W,hTest d i N h,?_⟩
  intro k
  let v := roster d k
  have hv : PureWeight d v := roster_pure d k
  apply (VisibleFlow.recorded_iff hWorks.1 hv).mpr
  have hAt : fam R v i N = W.column v :=
    (realized hR d v hv i N h).trans
      (actualOldPhysicalChartColumns_at432 s C d i N h v)
  change fam R v - repeatRow (W.column v) ∈ NullTwist.kernelAt tr i N
  have hz : (fam R v - repeatRow (W.column v)) i N = 0 := by
    change fam R v i N - W.column v = 0
    rw [hAt,sub_self]
  intro γ U x
  simp [hz]

end ActualOldVisiblePhysical432
