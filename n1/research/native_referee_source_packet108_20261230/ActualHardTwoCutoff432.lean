import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
noncomputable section
namespace ActualHardTwoCutoff432
open Matrix
abbrev SU2 := specialUnitaryGroup (Fin 2) ℂ

theorem reflected_trace (g h : SU2) :
    (trace (h⁻¹*g⁻¹*h).val).re = (trace g.val).re := by
  change (trace (star h.val * star g.val * h.val)).re = (trace g.val).re
  have hh : h.val * star h.val = 1 :=
    mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp h.property).1
  rw [trace_mul_comm,←mul_assoc,hh,one_mul,star_eq_conjTranspose,trace_conjTranspose]
  rfl

/-- Current Paper.IsCutoff.smooth supplies exactly this trace factor
c(g)=k(ReTr g). The Wilson factor is its literal target definition. -/
theorem literal_wilson_collar_invariant (β : ℝ) (c : SU2→ℝ)
    (hc : ∃ k : ℝ→ℝ, ∀ g, c g=k (trace g.val).re) (g h : SU2) :
    Real.exp (β/2*(trace (h⁻¹*g⁻¹*h).val).re)*c (h⁻¹*g⁻¹*h) =
      Real.exp (β/2*(trace g.val).re)*c g := by
  rcases hc with ⟨k,hk⟩
  rw [hk,hk g,reflected_trace]

#print axioms reflected_trace
#print axioms literal_wilson_collar_invariant
end ActualHardTwoCutoff432
