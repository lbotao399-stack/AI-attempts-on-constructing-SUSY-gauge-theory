import ActualOldPhysicalForceLocalGuardMarkEnvelope432
import ActualOldFirstBirthPhysicalRawScalarPrice432

/-! Local guard variant of actual first raw mark/scalar
price on expanded original reverse selected chart. No
global flag equality inferred after optional defaults.
True safe-p chart receipt for Wilson; other branches use
compact price and actual designated owner/tail. E1 τ
local protected or compact. Good collar has its own true
protected local ratio premise, not arbitrary offcap
evaluation. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {N M:ℕ+}{k J:ℕ}{Chart:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val)){x:Site N.val}

def actualOldFirstPhysicalRawLocalGuardPrice432
    (safe:OldPlaquetteIndex N.val→Bool)(U0:Config N.val)(β h t τ Ccollar:ℝ):
    ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J)→ℝ
  | .inl p=>actualOldFiniteE1ScaledCommonPrice432 h t τ x p
  | .inr (.inl p)=>actualOldFiniteE2EquationCommonPrice432 U0 β h t x p
  | .inr (.inr (i,c))=>actualOldPhysicalForceLocalGuardMarkPrice432 D safe β h t Ccollar i c

theorem actualOldFirstPhysicalRawLocalGuardPrice_bound432
    (hn:1<N.val)(U U0:Config N.val)(β h t τ Ccollar:ℝ)
    (hβ:0<β)(hh:0<h)(ht:0<t)(hτ:0≤τ)
    (safe:OldPlaquetteIndex N.val→Bool)
    (hGood:∀p,safe p=true→‖plaquette U p.1 p.2.1 p.2.2-1‖≤t)
    (hLeaf:∀ρ σ q:Fin 4,‖holonomy U x (cloverLeaves ρ σ q)-1‖≤τ)
    (hCollar:ActualOldProtectedCollarPrice432 D β t Ccollar U)(α:Fin 2)
    (p:ActualOldFirstFiniteMarkLabel432 (N:=N)(x:=x)(k:=k)(J:=J)):
    ‖actualOldCompleteRawMarkLocal432 β h t U α (actualOldFirstFiniteMarkDecode432 D p)‖≤
      actualOldFirstPhysicalRawLocalGuardPrice432 D safe U0 β h t τ Ccollar p:=by
  rcases p with p|p|⟨i,c⟩
  · exact actualOldFiniteE1ScaledCommonPrice_bound432 β h t τ hh ht hτ U x α p hLeaf
  · exact actualOldFiniteE2EquationCommonPrice_bound432 U U0 β h t hβ hh ht x α p
  · exact actualOldPhysicalForceLocalGuardMarkPrice_bound432 D hn β h t Ccollar hβ hh ht
      safe U α hGood hCollar i c

variable {E S K:Type}{mult:E→ℕ}
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (T:ActualOldFinalMergedKBranchData432 (K:=K) D R)
variable (follower:List (Slot N.val))(followerRead:List (OldPhysicalRead (N:=N)(M:=M)))
variable (which:Bool)
local notation "Q" => ActualOldFirstFiniteAdmittedLabel432 (k:=k)(J:=J) D R follower which
local notation "branch" => actualOldFirstFiniteBranch432 D R follower followerRead which
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))

def actualOldFirstBirthLocalGuardScalarPrice432
    (safe:OldPlaquetteIndex N.val→Bool)(U0:Config N.val)(β h t τ Ccollar:ℝ)
    (oldPrice:(Σe:E,Fin (mult e))→ℝ)(optionalPrice:S→ℝ)
    (kPrice:Q→Basis→ℝ)(compPrice:Fin Lw.count→Basis→ℝ)(divPrice:ℝ)
    (p:Q)(j:Fin Lw.count)(A C:Basis):ℝ:=
  actualOldFirstBirthScalarPrice432 R
    (actualOldFirstPhysicalRawLocalGuardPrice432 D safe U0 β h t τ Ccollar p.val)
    oldPrice optionalPrice (kPrice p A) (compPrice j C) divPrice

theorem actualOldFirstBirthLocalGuardScalarPrice_bound432
    (hn:1<N.val)(safe:OldPlaquetteIndex N.val→Bool)
    (U0:Config N.val)(β h t τ Ccollar:ℝ)
    (hβ:0<β)(hh:0<h)(ht:0<t)(hτ:0≤τ)
    (U:Chart→Config N.val)(α:Fin 2)
    (hGood:∀z p,safe p=true→‖plaquette (U z) p.1 p.2.1 p.2.2-1‖≤t)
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
      actualOldFirstBirthLocalGuardScalarPrice432 D R follower which Lw
        safe U0 β h t τ Ccollar oldPrice optionalPrice kPrice compPrice divPrice p j A C:=by
  intro z p j A C
  have hMark:=actualOldFirstPhysicalRawLocalGuardPrice_bound432 D hn (U z) U0 β h t τ Ccollar
    hβ hh ht hτ safe (hGood z) (hLeaf z) (hCollar z) α p.val
  exact actualOldFirstBirthScalarPrice_bound432 D R (branch p A C) T β h t (U z) α
    (oldScalar z) (optionalScalar z) (baseK z) (Lw.word j z) (d0 z) _ oldPrice optionalPrice _ _ _
    hMark (hOld z) (hOptional z) (hK z p A C) (hComp z j C) (hDiv z)

end
end Step17Source.Occupied.Marked
