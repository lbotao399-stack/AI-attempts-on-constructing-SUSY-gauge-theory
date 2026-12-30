import CoreBump
import CoreClaim

/-!
# Norm totality from the zero energy order alone
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem total_of_zero (U : PoincareRep H) (W : Submodule ℂ U.smooth)
    (h : ∀ v : U.smooth, ∀ ε : ℝ, 0 < ε → ∃ w ∈ W, ‖((v-w : U.smooth) : H)‖ < ε) :
    Total U W := by
  intro z
  refine Metric.mem_closure_iff.mpr fun ε p => ?_
  obtain ⟨f,e⟩ := simultaneous U (fun _ : Unit => z) _ (half_pos p)
  let v : U.smooth := ⟨smear U f z,smear_mem_smooth U f z⟩
  have a : dist z (v : H) < ε/2 := (dist_pi_lt_iff (half_pos p)).mp e ()
  obtain ⟨w,hw,b⟩ := h v _ (half_pos p)
  have d : dist (v : H) (w : H) < ε/2 := by rwa [dist_eq_norm]
  refine ⟨(w : H),⟨w,hw,rfl⟩,?_⟩
  exact (dist_triangle z (v : H) (w : H)).trans_lt (by linarith)

theorem total_of_sym (a : SYM T) : Total T.U T.localVectors := by
  apply total_of_zero
  intro v ε p
  obtain ⟨w,hw,b⟩ := a.cyclic v 0 ε p
  rw [PoincareRep.energy,pow_zero,Module.End.one_apply] at b
  exact ⟨w,hw,b⟩

#print axioms LocalCore.total_of_zero
#print axioms LocalCore.total_of_sym
end LocalCore
