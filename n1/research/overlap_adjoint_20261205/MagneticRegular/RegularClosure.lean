import RegularInverse

/-!
# No boundary defect on the maximal domain. Exact graph closure and complementary gap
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

theorem graph_core (b : weakGraph s X Y) :
    ∃ v : ℕ → twistedTests, Tendsto (fun j => testColumn (v j)) atTop (𝓝 X) ∧
        Tendsto (fun j => testDirac s.ε (v j)) atTop (𝓝 Y) := by
  obtain ⟨u,_,h,v,a,c⟩ := reduced_solution (weak_graph_range b)
  obtain ⟨w,p,q⟩ := fixed_in_tests (weak_graph_fibre b h)
  refine ⟨fun j => w+v j,?_,?_⟩
  · simp only [map_add,p]
    simpa only [sub_add_cancel] using tendsto_const_nhds.add a (a:=X-u)
  · simpa only [map_add,q,zero_add] using c

theorem weak_graph_iff_limit (s : Selection) (X Y : CellSpace) :
    weakGraph s X Y ↔
      ∃ v : ℕ → twistedTests, Tendsto (fun j => testColumn (v j)) atTop (𝓝 X) ∧
        Tendsto (fun j => testDirac s.ε (v j)) atTop (𝓝 Y) :=
  ⟨graph_core,fun ⟨v,a,b⟩ => graph_seq_closed (fun j => core_green s (v j)) a b⟩

theorem maximal_green {A B : CellSpace} (a : weakGraph s X Y) (b : weakGraph s A B) :
    ⟪X,B⟫_ℂ + ⟪Y,A⟫_ℂ = 0 := by
  obtain ⟨v,p,q⟩ := graph_core b
  refine tendsto_nhds_unique
    ((tendsto_const_nhds.inner (𝕜:=ℂ) q).add (tendsto_const_nhds.inner (𝕜:=ℂ) p)) ?_
  exact tendsto_const_nhds.congr fun j => (a (v j)).symm

theorem exact_range : (∃ X, weakGraph s X Y) ↔ Y ∈ (continuumSpace s)ᗮ := by
  refine ⟨fun ⟨_,b⟩ => weak_graph_range b,fun b => ?_⟩
  obtain ⟨x,_,h,_⟩ := reduced_solution b
  exact ⟨x,h⟩

theorem maximal_estimate (b : weakGraph s X Y) :
    ‖X-limitingProjection s X‖ ≤ 96/s.ε * ‖Y‖ := by
  obtain ⟨v,h,t⟩ := graph_core b
  exact le_of_tendsto_of_tendsto'
    (h.sub ((limitingProjection s).continuous.tendsto X |>.comp h)).norm
    (t.norm.const_mul _) (fun j => (test_cut s (v j)).2)

theorem maximal_gap (b : weakGraph s X Y) (a : X ∈ (continuumSpace s)ᗮ) :
    s.ε/96 * ‖X‖ ≤ ‖Y‖ := by
  have h := maximal_estimate b
  rw [project_zero a,sub_zero] at h
  have p := s.shift.1
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ s.ε/96)).trans_eq
    (by field_simp; ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.graph_core
#print axioms XuGap.MagneticGrid.weak_graph_iff_limit
#print axioms XuGap.MagneticGrid.maximal_green
#print axioms XuGap.MagneticGrid.exact_range
#print axioms XuGap.MagneticGrid.maximal_estimate
#print axioms XuGap.MagneticGrid.maximal_gap
