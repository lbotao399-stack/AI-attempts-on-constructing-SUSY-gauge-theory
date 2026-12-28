import XuGap.LocalReadings
import XuGap.LocalTranslation

/-!
# A compact polynomial on one energy band is bounded into the full space

Only the formal adjoint and density are needed for the closed graph.
No norm bound on the uncompressed smeared product is assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)

def CoreField.rawInput (d : ℝ) : H →ₗ[ℂ] H :=
  S.resolution.smooth.subtype.comp (A.act.comp (S.input d).includeBand)

theorem CoreField.raw_continuous (d : ℝ) : Continuous (A.rawInput d) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u x y hx hy
  apply sub_eq_zero.mp
  apply S.resolution.dense.eq_zero_of_inner_left (𝕜 := ℂ)
  intro v
  rw [inner_sub_left,sub_eq_zero]
  have ha := hy.inner (𝕜 := ℂ) (tendsto_const_nhds (x := (v:H)))
  have hb := ((S.cut d).continuous.continuousAt.tendsto.comp hx).inner
    (𝕜 := ℂ) (tendsto_const_nhds (x := (A.back v:H)))
  change _ = ⟪(A.act ((S.input d).includeBand x) : H),(v:H)⟫_ℂ
  rw [A.formal]
  apply tendsto_nhds_unique ha
  exact hb.congr' (Eventually.of_forall fun n => (A.formal ((S.input d).includeBand (u n)) v).symm)

def CoreField.inputOp (d : ℝ) : H →L[ℂ] H :=
  ⟨A.rawInput d,A.raw_continuous d⟩

theorem CoreField.input_value (d : ℝ) (v : H) :
    A.inputOp d v = (A.act ((S.input d).includeBand v) : H) := rfl

def CoreField.corner (e : GapScale) (b : ℝ) :=
  S.cut (b*e) * A.inputOp (b*e)

theorem CoreField.corner_value (e : GapScale) (b : ℝ) (u v : H) :
    ⟪u,A.corner e b v⟫_ℂ =
      ⟪((S.input (b*e)).includeBand u : H),(A.act ((S.input (b*e)).includeBand v) : H)⟫_ℂ := by
  rw [corner,ContinuousLinearMap.mul_apply,← (S.cut_band _).hermitian]
  rfl

theorem CoreField.corner_star (e : GapScale) :
    adjointSlice (A.corner e) = A.reverse.corner e := by
  funext b
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [adjointSlice,ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,A.corner_value,
    inner_conj_symm,A.formal,A.reverse.corner_value]
  rfl

#print axioms XuGap.CoreField.raw_continuous
#print axioms XuGap.CoreField.input_value
#print axioms XuGap.CoreField.corner_value
#print axioms XuGap.CoreField.corner_star

end XuGap
