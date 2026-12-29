import VisibleModes.VisibleSelection
import Mathlib.LinearAlgebra.Trace

/-! Bare gauge event of at least n directions below the strict cut.
Multiplicity is the trace of the full idempotent. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable (s : ActualU1ResidualStage)
local notation "R" => s.reference
local notation "A" => s.reference.spacing

theorem visible_trace_rank {I : Type} [Fintype I] [DecidableEq I]
    (E : Matrix I I ℂ) (h : E*E = E) : E.trace = (E.rank : ℂ) := by
  have p : LinearMap.IsProj (LinearMap.range E.mulVecLin) E.mulVecLin := by
    refine ⟨fun x => ⟨x,rfl⟩,?_⟩
    rintro _ ⟨x,rfl⟩
    simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,h]
  have t := p.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I),LinearMap.toMatrix_eq_toMatrix',
    ← Matrix.toLin'_apply',LinearMap.toMatrix'_toLin'] at t
  exact t

theorem visible_cut_borel (b : ℝ) (i j : s.reference.slots) :
    Measurable fun U => visible_cut s U b i j := by
  let F := fun (U : s.reference.gaugeConfig) t =>
    if Real.sqrt t < A*b then bAtom R U t i j else 0
  have e (U : s.reference.gaugeConfig) :
      visible_cut s U b i j = ∑ t ∈ heights R U, F U t := by
    rw [visible_cut,Matrix.sum_apply,Finset.sum_filter]
    exact Finset.sum_congr rfl fun t ht => by
      simp only [F,bAtom_eq R ((mem_heights R _).mp ht).1]
  simp_rw [e]
  refine measurable_height_sum R ?_
  intro t ht
  exact Measurable.ite (measurableSet_lt (Real.continuous_sqrt.measurable.comp ht)
    measurable_const) (bAtom_entry R ht i j) measurable_const

def visible_many (b : ℝ) (k : ℕ) := {U | k ≤ (visible_cut s U b).rank}

theorem visible_many_borel (b : ℝ) (k : ℕ) : MeasurableSet (visible_many s b k) := by
  have m : Measurable fun U => (visible_cut s U b).trace :=
    Finset.measurable_sum _ fun i _ => visible_cut_borel s b i i
  have h (U : s.reference.gaugeConfig) :
      visible_cut s U b * visible_cut s U b = visible_cut s U b := by
    by_cases e : gaugeDensity s.reference.beta U = 0
    · simp only [visible_cut,off_heights R e,Finset.filter_empty,Finset.sum_empty,mul_zero]
    · exact visible_nested s U e le_rfl
  have t : visible_many s b k = {U | (k:ℝ) ≤ (visible_cut s U b).trace.re} := by
    ext U
    simp only [visible_many,Set.mem_setOf_eq,visible_trace_rank _ (h U),Complex.natCast_re,
      Nat.cast_le]
  rw [t]
  exact measurableSet_le measurable_const (Complex.measurable_re.comp m)

#print axioms XuGap.visible_trace_rank
#print axioms XuGap.visible_cut_borel
#print axioms XuGap.visible_many
#print axioms XuGap.visible_many_borel
end XuGap
