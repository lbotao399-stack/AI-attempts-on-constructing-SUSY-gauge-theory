import EbTClaim
import EbTDelta
import EbYShift

/-! Composition of the discrete word maps equals the spectral quotient,
with the same sign and the same total heat width on every derivative. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction ChiralValues WordEstimate OsReflection
open WordShift SlabTransfer SlabCoefficients SlabDensity
namespace SlabTrace
variable {T : Theory} {I : Type} {B : T.U.BorelCalculus}
variable {E : I → T.U.smooth} {C : ℝ≥0 → I → I}

theorem side_succ (r : Retreat C) (s h : ℝ≥0) (m : ℕ) (x : I →₀ ℂ) :
    side C s h (m+1) x = SlabCoefficients.difference C s h (side C s h m x) := by
  have k (z : I →₀ ℂ) : shift C s (shift C h z) = shift C h (shift C s z) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,shift_add r,shift_add r,add_comm]
  simp only [side,pow_succ',SlabCoefficients.difference,Module.End.mul_apply,LinearMap.smul_apply,
    map_smul,LinearMap.sub_apply,Module.End.one_apply,map_sub]
  rw [k]

theorem quotient_read (g : ShiftedWords B C E) {s h : ℝ≥0} (u : 0 < s) (d : 0 < h)
    (x : I →₀ ℂ) :
    (WordEstimate.read E (SlabCoefficients.difference C s h x) : T.H) =
      quotient B s h (WordEstimate.read E x) := by
  rw [SlabCoefficients.difference,LinearMap.smul_apply,Module.End.mul_apply,map_smul,
    Submodule.coe_smul_of_tower,shift_read g u,LinearMap.sub_apply,Module.End.one_apply,
    map_sub,shift_read g d,quotient_apply]
  rfl

#print axioms SlabTrace.side_succ
#print axioms SlabTrace.quotient_read
end SlabTrace
