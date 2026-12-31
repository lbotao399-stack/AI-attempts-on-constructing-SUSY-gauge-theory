import ActualOldE1E2GroupedBarePathRoster
import ActualOriginalE2NumberedRawMarkRoster

/-! Direct actual old raw coefficient path roster at first marked
input. The E1 identity part is absent by opposite chirality; the
E2 Ddot identity part is identically frozen. Every trace/contact
and triple has actual physical marked D-path, not a full matrix
entry as one fake local coefficient. The density-force branch
uses the separate numbered physical positive plaquette roster.
-/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

inductive ActualOldEquationRawPath (n k:ℕ) where
  | e1 (a:Fin 3)(b:Fin 2)(i:Slot n)(d:ActualOldGroupedSignPath n k)
  | e2Trace (ν:Fin 4)(a:Fin 3)(b:Fin 2)(q:Slot n)(d:ActualOldGroupedSignPath n k)
  | e2Row (ν:Fin 4)(a:Fin 3)(b:Fin 2)(i:Slot n)(d:ActualOldGroupedSignPath n k)
  | e2Triple (ν:Fin 4)(i j l q:Slot n)(d:ActualOldGroupedSignPath n k)

def actualOldEquationPathWord {k:ℕ}(x:Site n):ActualOldEquationRawPath n k→List (Slot n)
  | .e1 _ _ i _=>[i]
  | .e2Trace _ a b _ _=>[actualOldLocalMinusSlot x a b]
  | .e2Row _ _ _ i _=>[i]
  | .e2Triple _ i j _ q _=>[i,j,q]

/-- Signed physical coefficients with actual ht and beta,
before field-order phase and before common unmarked scalar. -/
def actualOldEquationPathCoeff {k:ℕ}(β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    ActualOldEquationRawPath n k→ℂ
  | .e1 a b i d=>
      if originalMinusSlot i then
        (2/((h*t:ℝ):ℂ))*
          curvatureSpin U x a (originalPlusIndex α) (originalPlusIndex b)*
          actualOldTrueGroupedDPathCoeff U x i.1 d (originalPlusIndex b,a) i.2
      else 0
  | .e2Trace ν a b q d=>
      (1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
        (2/(β:ℂ))*(1/2:ℂ)*
        actualOldTrueGroupedDPathSiteStrike U x ν a q.1 q.1 d q.2 q.2
  | .e2Row ν a b i d=>
      if originalMinusSlot i then
        -(1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
          (2/(β:ℂ))*
          actualOldTrueGroupedDPathSiteStrike U x ν a x i.1 d (originalMinusIndex b,a) i.2
      else 0
  | .e2Triple ν i j l q d=>
      if i.1=x ∧ originalTripleChargeMinus i j q then
        (1/(β:ℂ))*(1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) i.2.1*
          charge j l*actualOldTrueGroupedDPathSiteStrike U x ν i.2.2 l.1 q.1 d l.2 q.2
      else 0

/-- Exact old physical local clover support for the first
equation. Keep every positive ordered plane and every actual
four-leaf route, even if a scalar spin coefficient cancels. -/
def actualOldFullCloverReads (x:Site n):Finset (Link n):=
  (Finset.univ:Finset (Fin 4×Fin 4×Fin 4)).biUnion fun p=>
    (actualOldRouteRead x (cloverLeaves p.1 p.2.1 p.2.2)).toFinset

def actualOldEquationPathReads {k:ℕ}(x:Site n):ActualOldEquationRawPath n k→Finset (Link n)
  | .e1 _ _ i d=>actualOldFullCloverReads x∪actualOldGroupedSignPathReads x i.1 d
  | .e2Trace ν _ _ q d=>actualOldGroupedDPathStrikeReads x ν q.1 q.1 d
  | .e2Row ν _ _ i d=>actualOldGroupedDPathStrikeReads x ν x i.1 d
  | .e2Triple ν _ _ l q d=>actualOldGroupedDPathStrikeReads x ν l.1 q.1 d

/-- Actual source mark key is its entire grouped read hull.
The final component joins this hull to true source root and
actual retained word; no fake local root for a closed trace
on a distant q. -/
def actualOldEquationPathDegree {k:ℕ}:ActualOldEquationRawPath n k→ℕ
  | .e1 _ _ _ d=>actualOldGroupedSignPathDegree d
  | .e2Trace _ _ _ _ d=>actualOldGroupedSignPathDegree d
  | .e2Row _ _ _ _ d=>actualOldGroupedSignPathDegree d
  | .e2Triple _ _ _ _ _ d=>actualOldGroupedSignPathDegree d

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.actualOldEquationPathCoeff
