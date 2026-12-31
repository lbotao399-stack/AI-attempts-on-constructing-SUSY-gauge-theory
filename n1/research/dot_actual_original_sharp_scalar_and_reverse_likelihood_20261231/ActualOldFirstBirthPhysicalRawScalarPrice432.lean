import ActualOldE1CloverActualPositiveLeafRebind432
import ActualOldFirstBirthScalarPrice432

/-! Direct actual first complete chosen birth scalar price:
replace hMark callback by the literal physical common raw
equation/force roster. Actual numbered E, optional, WHOLE
final merged K, whole comparison/CAR and divisor retain
their own actual per-label genuine source prices. No
factorization of these joint physical roles. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{k J:ℕ}{Chart:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}
variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)
variable (follower:List (Slot N.val))(followerRead:List Read)
variable (which:Bool)
local notation "Q" => ActualOldFirstFiniteAdmittedLabel432 (k:=k)(J:=J) D R follower which
local notation "branch" => actualOldFirstFiniteBranch432 D R follower followerRead which
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))

/-- Same actual selected p and actual merged K replacement
can have a different price from another raw label. Keep
kPrice p A (not replace by fixed owner factor). Same whole
comparison word/basis j,C and true original divisor. -/
def actualOldFirstBirthPhysicalRawScalarPrice432
    (U0:Config N.val)(β h t τ Ccollar:ℝ)
    (oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice:Q→Basis→ℝ)(compPrice:Fin Lw.count→Basis→ℝ)(divPrice:ℝ)
    (p:Q)(j:Fin Lw.count)(A C:Basis):ℝ:=
  actualOldFirstBirthScalarPrice432 R
    (actualOldFirstPhysicalRawCommonPrice432 D U0 β h t τ Ccollar p.val)
    oldPrice optionalPrice (kPrice p A) (compPrice j C) divPrice

theorem actualOldFirstBirthPhysicalRawScalarPrice_bound432
    (hn:1<N.val)(U0:Config N.val)(β h t τ Ccollar t0:ℝ)
    (hβ:0<β)(hh:0<h)(ht:0<t)(hτ:0≤τ)(hT0:t0≤t)
    (U:Chart→Config N.val)(α:Fin 2)
    (hFlag:∀z,D.flags=actualOldStartupFlags432 t0 (U z))
    (hLeaf:∀z:Chart,∀ρ σ q:Fin 4,‖holonomy (U z) x (cloverLeaves ρ σ q)-1‖≤τ)
    (hCollar:∀z,ActualOldProtectedCollarPrice432 D β t Ccollar (U z))
    (oldScalar:Chart→E→ℂ)(optionalScalar:Chart→S→ℂ)
    (baseK:Chart→K→OldInheritedExt432 N.val)(d0:Chart→ℂ)
    (oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice:Q→Basis→ℝ)(compPrice:Fin Lw.count→Basis→ℝ)(divPrice:ℝ)
    (hOld:∀z e∈R.oldE,‖oldScalar z e.1‖≤oldPrice e)
    (hOptional:∀z s∈R.optionalS,‖optionalScalar z s‖≤optionalPrice s)
    (hK:∀z p A C,‖actualOutputCoefficient (branch p A C).oldBasis
      (actualOldMergedKProduct432 D T.roster (U z) (baseK z)
        (actualOldCompleteRawMarkReplacement432 (U z) (branch p A C).mark))‖≤kPrice p A)
    (hComp:∀z j C,‖actualOutputCoefficient C
      ((Lw.word j z).term.1 • actualComparisonCanonicalSymbol (Lw.word j z).term.2)‖≤compPrice j C)
    (hDiv:∀z,‖d0 z‖≤divPrice):
    ∀z p j A C,‖actualOldFirstRawBirthChosenWordScalar432 D R (branch p A C) T
      β h t (U z) α (oldScalar z) (optionalScalar z) (baseK z) (Lw.word j z) (d0 z)‖≤
      actualOldFirstBirthPhysicalRawScalarPrice432 D R follower which Lw U0 β h t τ Ccollar
        oldPrice optionalPrice kPrice compPrice divPrice p j A C:=by
  intro z p j A C
  have hMark:=actualOldFirstPhysicalRawCommonPrice_bound432 D hn (U z) U0 β h t τ Ccollar t0
      hβ hh ht hτ hT0 (hFlag z) (hLeaf z) (hCollar z) α p.val
  exact actualOldFirstBirthScalarPrice_bound432 D R (branch p A C) T β h t (U z) α
    (oldScalar z) (optionalScalar z) (baseK z) (Lw.word j z) (d0 z) _ oldPrice optionalPrice _ _ _
    hMark (hOld z) (hOptional z) (hK z p A C) (hComp z j C) (hDiv z)

end
end Step17Source.Occupied.Marked
