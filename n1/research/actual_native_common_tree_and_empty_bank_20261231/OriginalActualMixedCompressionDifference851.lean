import OriginalActualCompressionGramPaths851
import Mathlib.Tactic

/-! The two fixed-space Gram differences on the identical aligned
compatible projector/graph. The only difference is the actual smooth
column paths. Signed sums are taken before the perturbation is priced. -/
namespace OriginalActualCompressionGramPaths851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open scoped Matrix BigOperators
noncomputable section
variable {f g c : Type} [Fintype f] [Fintype g] [Fintype c]

theorem actualMixedGramDifference (Af0 Af1 : PathMatrix c f)
    (Ag0 Ag1 : PathMatrix c g) (B P : PathMatrix f f)
    (Hc : PathMatrix g g) :
    signed (actualZPath Af1 Ag1 B P Hc) -
      signed (actualZPath Af0 Ag0 B P Hc) =
      let R0 := signed (actualRPath Af0 Ag0 B)
      let Δ := signed (actualRPath Af1 Ag1 B) - R0
      let C := Matrix.fromBlocks (signed P) 0 0 (signed Hc)
      Δ*C*R0.conjTranspose + R0*C*Δ.conjTranspose + Δ*C*Δ.conjTranspose := by
  dsimp
  rw [actualZPath_signed,actualZPath_signed]
  simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem actualMixedGramPrimeDifference [DecidableEq f] [DecidableEq g]
    (Af0 Af1 : PathMatrix c f) (Ag0 Ag1 : PathMatrix c g)
    (B P Pc : PathMatrix f f) (H Hc : PathMatrix g g)
    (hPc : signed Pc = 1-signed P) (hHc : signed Hc = 1-signed H) :
    signed (actualZprimePath Af1 Ag1 B P Pc H Hc) -
      signed (actualZprimePath Af0 Ag0 B P Pc H Hc) =
      let R0 := signed (actualRPath Af0 Ag0 B)
      let Δ := signed (actualRPath Af1 Ag1 B) - R0
      let C := Matrix.fromBlocks (signed P) 0 0 (signed Hc)
      C*Δ.conjTranspose*R0*C + C*R0.conjTranspose*Δ*C +
        C*Δ.conjTranspose*Δ*C := by
  dsimp
  rw [actualZprimePath_signed _ _ _ _ _ _ _ hPc hHc,
    actualZprimePath_signed _ _ _ _ _ _ _ hPc hHc]
  simp only [Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
  abel
end
end OriginalActualCompressionGramPaths851
#print axioms OriginalActualCompressionGramPaths851.actualMixedGramDifference
#print axioms OriginalActualCompressionGramPaths851.actualMixedGramPrimeDifference
