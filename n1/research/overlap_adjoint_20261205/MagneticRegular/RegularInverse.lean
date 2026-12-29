import RegularSplit

/-!
# Construct the reduced inverse from smooth test images without a Fredholm assumption
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}
open Module Submodule
variable {s : Selection} {X Y Z : CellSpace}
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n : ℕ} [NeZero n] {A : Config n} {B : ℝ}

theorem approx_range (h : Y ∈ (continuumSpace s)ᗮ) :
    ∃ v : ℕ → twistedTests, (∀ j, testColumn (v j) ∈ (continuumSpace s)ᗮ) ∧
      Tendsto (fun j => testDirac s.ε (v j)) atTop (𝓝 Y) := by
  rw [←image_dense] at h
  obtain ⟨y,a,t⟩ := mem_closure_iff_seq_limit.mp
    (show Y ∈ closure (↑(LinearMap.range (testDirac s.ε)) : Set CellSpace) from h)
  have b (j : ℕ) : ∃ v : twistedTests, testColumn v ∈ (continuumSpace s)ᗮ ∧
      testDirac s.ε v = y j := by
    obtain ⟨u,k⟩ := LinearMap.mem_range.mp (a j)
    rw [←k]
    exact project_test s u
  choose v p q using b
  exact ⟨v,p,t.congr fun j => (q j).symm⟩

theorem reduced_core (v : twistedTests) (h : testColumn v ∈ (continuumSpace s)ᗮ) :
    ‖testColumn v‖ ≤ 96/s.ε*‖testDirac s.ε v‖ := by
  simpa only [project_zero h,sub_zero] using (test_cut s v).2

theorem reduced_cauchy (v : ℕ → twistedTests)
    (p : ∀ j, testColumn (v j) ∈ (continuumSpace s)ᗮ)
    (t : Tendsto (fun j => testDirac s.ε (v j)) atTop (𝓝 Y)) :
    CauchySeq (fun j => testColumn (v j)) := by
  have q := s.shift.1
  have r : 0 < 96/s.ε := by positivity
  rw [Metric.cauchySeq_iff]
  intro δ d
  obtain ⟨N,u⟩ := Metric.cauchySeq_iff.mp t.cauchySeq (δ/(96/s.ε)) (by positivity)
  refine ⟨N, fun i a j b => ?_⟩
  have e := reduced_core (s:=s) (v i-v j) (by rw [map_sub]; exact sub_mem (p i) (p j))
  rw [map_sub,map_sub] at e
  have k := (lt_div_iff₀' r).mp (u i a j b)
  rw [dist_eq_norm] at k ⊢
  exact e.trans_lt k

theorem reduced_solution (h : Y ∈ (continuumSpace s)ᗮ) :
    ∃ X ∈ (continuumSpace s)ᗮ, weakGraph s X Y ∧
      ∃ v : ℕ → twistedTests, Tendsto (fun j => testColumn (v j)) atTop (𝓝 X) ∧
        Tendsto (fun j => testDirac s.ε (v j)) atTop (𝓝 Y) := by
  obtain ⟨v,p,t⟩ := approx_range h
  obtain ⟨x,b⟩ := cauchySeq_tendsto_of_complete (reduced_cauchy v p t)
  exact ⟨x,(continuumSpace s).isClosed_orthogonal.mem_of_tendsto b (Eventually.of_forall p),
    graph_seq_closed (fun j => core_green s (v j)) b t,v,b,t⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.approx_range
#print axioms XuGap.MagneticGrid.reduced_core
#print axioms XuGap.MagneticGrid.reduced_cauchy
#print axioms XuGap.MagneticGrid.reduced_solution
