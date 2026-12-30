import OriginalActualThreeListPhysicalPaths851
import Mathlib.Tactic

/-! Literal original Curvature (4) two fixed-space compression Grams and
Determinant (6) actual occupied rows, using the complete occurrence
path matrices, not abs of numerical products. -/
namespace OriginalActualCompressionGramPaths851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open scoped BigOperators Matrix
noncomputable section
variable {f g c:Type}[Fintype f][Fintype g][Fintype c]

def diagPath (P:PathMatrix f f)(Hc:PathMatrix g g):PathMatrix (Sum f g) (Sum f g):=
  rowPath (colPath P zeroPath) (colPath zeroPath Hc)

def actualRPath (Af:PathMatrix c f)(Ag:PathMatrix c g)(B:PathMatrix f f):PathMatrix c (Sum f g):=
  colPath (mulPath Af B) Ag

def actualZPath (Af:PathMatrix c f)(Ag:PathMatrix c g)(B P:PathMatrix f f)(Hc:PathMatrix g g):PathMatrix c c:=
  mulPath (mulPath (actualRPath Af Ag B) (diagPath P Hc)) (adjPath (actualRPath Af Ag B))

def actualZprimePath (Af:PathMatrix c f)(Ag:PathMatrix c g)(B P Pc:PathMatrix f f)(H Hc:PathMatrix g g):PathMatrix (Sum f g) (Sum f g):=
  addPath (mulPath (mulPath (mulPath (diagPath P Hc) (adjPath (actualRPath Af Ag B)))
    (actualRPath Af Ag B)) (diagPath P Hc)) (diagPath Pc H)

omit [Fintype f] [Fintype g] in
theorem diagPath_signed (P:PathMatrix f f)(Hc:PathMatrix g g):signed (diagPath P Hc)=Matrix.fromBlocks (signed P) 0 0 (signed Hc):=by
  simp only [diagPath,rowPath_signed,colPath_signed,zeroPath_signed]
  ext i j; cases i <;> cases j <;> rfl

omit [Fintype g] [Fintype c] in
theorem actualRPath_signed (Af:PathMatrix c f)(Ag:PathMatrix c g)(B:PathMatrix f f):
    signed (actualRPath Af Ag B)=Matrix.fromCols (signed Af*signed B) (signed Ag):=by
  simp only [actualRPath,colPath_signed,signed_mulPath]

omit [Fintype c] in
theorem actualZPath_signed (Af:PathMatrix c f)(Ag:PathMatrix c g)(B P:PathMatrix f f)(Hc:PathMatrix g g):
    signed (actualZPath Af Ag B P Hc)=
      signed (actualRPath Af Ag B)*Matrix.fromBlocks (signed P) 0 0 (signed Hc)*(signed (actualRPath Af Ag B)).conjTranspose:=by
  simp only [actualZPath,signed_mulPath,diagPath_signed,adjPath_signed]

theorem actualZprimePath_signed (Af:PathMatrix c f)(Ag:PathMatrix c g)(B P Pc:PathMatrix f f)(H Hc:PathMatrix g g)
    [DecidableEq f][DecidableEq g](hPc:signed Pc=1-signed P)(hHc:signed Hc=1-signed H):
    signed (actualZprimePath Af Ag B P Pc H Hc)=
      (Matrix.fromBlocks (signed P) 0 0 (signed Hc))*((signed (actualRPath Af Ag B)).conjTranspose)*
      signed (actualRPath Af Ag B)*(Matrix.fromBlocks (signed P) 0 0 (signed Hc))+
      1-Matrix.fromBlocks (signed P) 0 0 (signed Hc):=by
  simp only [actualZprimePath,signed_addPath,signed_mulPath,diagPath_signed,adjPath_signed]
  rw [add_sub_assoc]
  congr 1
  rw [hPc,hHc]
  ext i j
  cases i <;> cases j <;> simp [Matrix.fromBlocks,Matrix.one_apply]

/-- Actual inverse row process: left Gram inverse from its complete
source, then the physical Pcal R† prefactor. This is the same K,T,
not an inverse of the raw overlap or a second conditional chart. -/
def actualKTPath (Af:PathMatrix c f)(Ag:PathMatrix c g)(B P:PathMatrix f f)(Hc:PathMatrix g g)(Zinv:PathMatrix c c):PathMatrix (Sum f g) c:=
  mulPath (mulPath (diagPath P Hc) (adjPath (actualRPath Af Ag B))) Zinv

def leftPath (A:PathMatrix (Sum f g) c):PathMatrix f c where
  Path i j:=A.Path (Sum.inl i) j
  finite _ _:=A.finite _ _
  coef _ _:=A.coef _ _
  weight _ _:=A.weight _ _
  weight_nonneg _ _:=A.weight_nonneg _ _

def rightPath (A:PathMatrix (Sum f g) c):PathMatrix g c where
  Path i j:=A.Path (Sum.inr i) j
  finite _ _:=A.finite _ _
  coef _ _:=A.coef _ _
  weight _ _:=A.weight _ _
  weight_nonneg _ _:=A.weight_nonneg _ _

theorem actualKTPath_signed [DecidableEq c] (Af:PathMatrix c f)(Ag:PathMatrix c g)(B P:PathMatrix f f)(Hc:PathMatrix g g)(Zinv:PathMatrix c c)
    (hI:signed Zinv = (signed (actualZPath Af Ag B P Hc))⁻¹):
    signed (actualKTPath Af Ag B P Hc Zinv)=
      Matrix.fromBlocks (signed P) 0 0 (signed Hc)*(signed (actualRPath Af Ag B)).conjTranspose*
      (signed (actualZPath Af Ag B P Hc))⁻¹:=by
  simp only [actualKTPath,signed_mulPath,diagPath_signed,adjPath_signed,hI]

/-- Literal Determinant(6) path source, with its actual occupied and
complement, particle and hole outputs in the correct orientation. -/
def occupiedPath (B:PathMatrix f f)(K:PathMatrix f c)(Af:PathMatrix c f):PathMatrix f f:=mulPath (mulPath B K) Af

def holePath (B:PathMatrix f f)(K:PathMatrix f c)(Ag:PathMatrix c g)(H:PathMatrix g g):PathMatrix f g:=
  mulPath (mulPath (mulPath B K) Ag) H

def particleAdjPath (T:PathMatrix g c)(Af:PathMatrix c f):PathMatrix g f:=mulPath T Af

theorem actualEndPath_signed (B:PathMatrix f f)(K:PathMatrix f c)(T:PathMatrix g c)(Af:PathMatrix c f)(Ag:PathMatrix c g)(H:PathMatrix g g):
    signed (occupiedPath B K Af)=signed B*signed K*signed Af ∧
    signed (holePath B K Ag H)=signed B*signed K*signed Ag*signed H ∧
    signed (particleAdjPath T Af)=signed T*signed Af:=by
  simp only [occupiedPath,holePath,particleAdjPath,signed_mulPath, and_self]

end
end OriginalActualCompressionGramPaths851
#print axioms OriginalActualCompressionGramPaths851.actualZPath_signed
#print axioms OriginalActualCompressionGramPaths851.actualZprimePath_signed
#print axioms OriginalActualCompressionGramPaths851.actualKTPath_signed
#print axioms OriginalActualCompressionGramPaths851.actualEndPath_signed
