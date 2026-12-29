import D4Bridge.DiagonalEnergy
import D4Bridge.KernelWords

/-! Use finite formal combinations of the original word catalogue. Both quadratic expressions involve only the entries indexed by the finite support. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {U : ℝ → H →L[ℂ] H} {f : H → H → ℕ → ℂ} {m : ℕ} {b : ℝ}


abbrev ExteriorRow (Z : ContinuumSector J Λ ι) := (exteriorWords Z) →₀ ℂ

def rowState (w : ExteriorRow Z) : H :=
  ∑ u ∈ w.support, w u • (u : H)

theorem row_span (Z : ContinuumSector J Λ ι) (x : H) :
    x ∈ exteriorSpan Z ↔ ∃ w : ExteriorRow Z, rowState w = x := by
  exact Finsupp.mem_span_iff_linearCombination ℂ (exteriorWords Z) x

def rowTest (w : ExteriorRow Z) (f : H → H → ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ u ∈ w.support, ∑ v ∈ w.support, conj (w u) * (w v * f u v j)

def rowGram (w : ExteriorRow Z) (m : ℕ) : ℝ :=
  (∑ u ∈ w.support, ∑ v ∈ w.support, conj (w u) * (w v *
    ⟪weightedBuffer J m u,weightedBuffer J m v⟫_ℂ)).re

theorem row_gram (w : ExteriorRow Z) (m : ℕ) :
    rowGram w m = ‖weightedBuffer J m (rowState w)‖ ^ 2 := by
  have h (x : H) : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [← h]
  simp only [rowGram,rowState,map_sum,map_smul]
  rw [sum_inner]
  simp only [inner_smul_left]
  simp only [inner_sum,inner_smul_right,Finset.mul_sum]

theorem row_limit (w : ExteriorRow Z) {A : H →L[ℂ] H}
    (h : ∀ u v, Tendsto (f u v) atTop (𝓝 ⟪u,A v⟫_ℂ)) :
    Tendsto (rowTest w f) atTop (𝓝 ⟪rowState w,A (rowState w)⟫_ℂ) := by
  simp only [rowState,map_sum,map_smul]
  rw [sum_inner]
  simp only [inner_smul_left]
  simp only [inner_sum,inner_smul_right,Finset.mul_sum]
  exact tendsto_finset_sum w.support fun u _ => tendsto_finset_sum w.support fun v _ =>
    ((h u v).const_mul (w v)).const_mul (conj (w u))

#print axioms XuGap.NativeSchwartz.ExteriorRow
#print axioms XuGap.NativeSchwartz.rowState
#print axioms XuGap.NativeSchwartz.row_span
#print axioms XuGap.NativeSchwartz.rowTest
#print axioms XuGap.NativeSchwartz.rowGram
#print axioms XuGap.NativeSchwartz.row_gram
#print axioms XuGap.NativeSchwartz.row_limit
end XuGap.NativeSchwartz
