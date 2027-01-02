import Step05ActualNativeDirectCoverPointLimit432
import ActualOldBareRealHistoryCore432
import ActualOrdinaryA0PhysicalScalarAbsCore432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Topology Matrix
open Filter
local notation "MC" n=>n+1
local instance directActualA0N(n:ℕ):NeZero (MC n):=⟨Nat.succ_ne_zero _⟩
/-- Exactly the original joint all-strike cell label: fine digit and
axis or one frame, plus the genuine external coarse strike, with color. -/
abbrev RawTopNativeDirectA0CellLabel432(L:ℕ):Type:=(((HistAlias L×Fin 4)⊕Unit)×Fin 3)⊕(Fin 4×Fin 3)
def rawTopNativeDirectA0CenteredLift432(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L):LiftVector:=
  fun i=>((r i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)
theorem rawTopNativeDirectA0CenteredLiftBound432(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L):
    ∀i,|(rawTopNativeDirectA0CenteredLift432 step r i:ℝ)|≤(step.L:ℝ)/2:=by
  intro i
  have hLo:-(step.L:ℤ)≤2*rawTopNativeDirectA0CenteredLift432 step r i:=by
    unfold rawTopNativeDirectA0CenteredLift432
    omega
  have hHi:2*rawTopNativeDirectA0CenteredLift432 step r i≤(step.L:ℤ):=by
    unfold rawTopNativeDirectA0CenteredLift432
    have h:=(r i).isLt
    omega
  have h1:-(step.L:ℝ)≤2*(rawTopNativeDirectA0CenteredLift432 step r i:ℝ):=by exact_mod_cast hLo
  have h2:2*(rawTopNativeDirectA0CenteredLift432 step r i:ℝ)≤(step.L:ℝ):=by exact_mod_cast hHi
  rw [abs_le]
  constructor <;> linarith

/-- The exact original real centered A0 Fourier coefficient, not a
new fit. Frame component zero; coarse strike the zero-displacement
identity. Every physical color slot remains present. -/
def rawTopNativeDirectA0CoverCoefficient432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep):
    RawTopNativeDirectA0CellLabel432 step.L→(Fin 4×Fin 3)→LiftVector→ℝ
  | .inl (.inl (r,i),c),q,z=>
    if c=q.2 then actualPhysicalFourierCoefficient (actualOrdinaryCellSymbol step.L
      (fun l p=>actualRegularA0Alias (actualOldDiagonalHistory432 steps) step
        (fun k=>(p k:ℂ)) l) (rawTopNativeDirectA0CenteredLift432 step r)) z i q.1 else 0
  | .inl (.inr (),_),_,_=>0
  | .inr p,q,z=>if p=q∧z=0 then 1 else 0

def rawTopNativeDirectA0AllCellMatrix432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(n:ℕ):
    Matrix (NativeSite (MC n)×RawTopNativeDirectA0CellLabel432 step.L) (NativeSite (MC n)×(Fin 4×Fin 3)) ℝ:=
  rawTopNativeDirectCoverCellEntry432 (rawTopNativeDirectA0CoverCoefficient432 steps step) n

theorem rawTopNativeDirectA0LiteralCoverAbs432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (p:RawTopNativeDirectA0CellLabel432 step.L)(q:Fin 4×Fin 3):
    Summable (fun z:LiftVector=>|rawTopNativeDirectA0CoverCoefficient432 steps step p q z|):=by
  classical
  rcases p with ⟨(⟨r,i⟩|u),c⟩|p
  · by_cases hc:c=q.2
    · simpa only [rawTopNativeDirectA0CoverCoefficient432,hc,if_true,actualOldHistorySourceEqual432] using
        actualFlagshipBareA0LiteralPhysicalCoeffAbs432 steps step hL hOdd hκ hL' hOdd' hJ hκ'
          (rawTopNativeDirectA0CenteredLift432 step r) i q.1
    · simp [rawTopNativeDirectA0CoverCoefficient432,hc]
  · cases u
    simp [rawTopNativeDirectA0CoverCoefficient432]
  · by_cases h:p=q
    · simp only [rawTopNativeDirectA0CoverCoefficient432,h,true_and,abs_ite,abs_one,abs_zero]
      apply summable_of_ne_finset_zero (s:={0})
      intro z hz
      simp at hz
      simp [hz]
    · simp [rawTopNativeDirectA0CoverCoefficient432,h]

theorem rawTopNativeDirectA0LiteralAllCellLimit432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (x y:LiftVector)(p:RawTopNativeDirectA0CellLabel432 step.L)(q:Fin 4×Fin 3):
    Tendsto (fun n:ℕ=>rawTopNativeDirectA0AllCellMatrix432 steps step n
      (fun j=>(x j:ZMod (MC n)),p) (fun j=>(y j:ZMod (MC n)),q)) atTop
      (𝓝 (rawTopNativeDirectA0CoverCoefficient432 steps step p q (y-x))):=
  rawTopNativeDirectCoverCellEntryLimit432 _ x y p q
    (rawTopNativeDirectA0LiteralCoverAbs432 steps step hL hOdd hκ hL' hOdd' hJ hκ' p q)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectA0LiteralCoverAbs432
#print axioms Step17Source.Occupied.Marked.rawTopNativeDirectA0LiteralAllCellLimit432
