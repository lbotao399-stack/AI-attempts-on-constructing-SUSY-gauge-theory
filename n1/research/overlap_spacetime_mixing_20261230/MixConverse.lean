import MixClaim
import MixAxis

/-!
# The reverse implication uses just a single unbounded family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem from_mixing (U : PoincareRep H) {Ω : H} (a : Mixing U Ω) : Unique U Ω := by
  intro v q
  have escape : Tendsto (fun t : ℝ => ‖t • axis 0‖) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop (0 : ℝ)] with t tb tp
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg tp,axis] using tb
  have e : v = ⟪Ω,v⟫_ℂ • Ω := by
    apply ext_inner_left ℂ
    intro w
    rw [inner_smul_right,mul_comm]
    have h := a escape v w
    simp only [q] at h
    exact tendsto_nhds_unique tendsto_const_nhds h
  exact Submodule.mem_span_singleton.mpr ⟨_,e.symm⟩

#print axioms SpacetimeMixing.from_mixing
end SpacetimeMixing
