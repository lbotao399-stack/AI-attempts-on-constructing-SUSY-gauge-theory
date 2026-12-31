import ActualCompressedOutputGraph432
import OriginalActualPhysicalPathProduct851

/-! Exact finite rooted graph and closed-scalar path assembly.
The analytic scalar logarithm is the actual Curvature contour
trace or relative log series, with every path label retained.
This module registers finite path terms, not contour convergence
or a replacement arbitrary analytic log. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalPathProduct851
open XuGap.ActualWickOrderedRecords851
open scoped BigOperators Matrix
variable {G Read : Type*} [Fintype G] [DecidableEq G] [LinearOrder (EndLabel G)]
variable {P : G→G→Type*} [∀ i j,Fintype (P i j)]

/-- Each actual graph path is a separate even quadratic occurrence
at particle/hole endpoints. Repeated paths with same endpoints remain
distinct labels until exterior multiplication. -/
def graphPathOccurrence (a : ∀ i j,P i j→ℂ) (i j : G) (p : P i j) : GraphExt G :=
  a i j p • openProduct (signedBasis (EndLabel G)) [.inl i,.inr j]

theorem actualGraphPathSum (a : ∀ i j,P i j→ℂ) :
    graphWord (actualPathMatrix a) =
      ∑i:G,∑j:G,∑p:P i j,graphPathOccurrence a i j p := by
  simp [graphWord,actualPathMatrix,graphPathOccurrence,Finset.sum_smul]

/-- Diagonal closed-path contribution, one actual root per trace
occurrence. Summing roots gives literal trace; no volume divisor,
no extra factor for repeated internal coordinate. -/
def scalarPathRoot (a : ∀ i j,P i j→ℂ) (i : G) : ℂ := ∑p:P i i,a i i p

theorem actualTracePathRoot (a : ∀ i j,P i j→ℂ) :
    Matrix.trace (actualPathMatrix a) = ∑i:G,scalarPathRoot a i := by
  rfl

/-- Multiplication expands through every true intermediate label; the
closed scalar product paths retain the read rosters of both factors. -/
theorem actualClosedProductTrace
    {Q:G→G→Type*} [∀i j,Fintype (Q i j)]
    (a:∀i j,P i j→ℂ)(b:∀i j,Q i j→ℂ) :
    Matrix.trace (actualPathMatrix a * actualPathMatrix b)=
      ∑i:G,∑p:ProductPath (P:=P) (Q:=Q) i i,productPathCoeff a b i i p := by
  rw [←actualPathProductMatrix]
  rfl

def actualClosedProductReads
    {Q:G→G→Type*} [∀i j,Fintype (Q i j)]
    (ra:∀i j,P i j→List Read)(rb:∀i j,Q i j→List Read)
    (i:G)(p:ProductPath (P:=P) (Q:=Q) i i):List Read:=
  productPathReads ra rb i i p

#print axioms actualGraphPathSum
#print axioms actualTracePathRoot
#print axioms actualClosedProductTrace
end Step17Source.Occupied.Marked
