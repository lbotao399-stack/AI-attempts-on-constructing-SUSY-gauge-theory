import ActualOldOrdinarySmoothEndL2DiffFromSingleStrip432
/-! Actual smooth inherited end value or true first fine forward
difference on the very same analytic cell symbol. Exact physical
coefficient/diff (not a fitted order-dependent kernel). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryEndOrder432(b:Bool):ℕ:=if b then 1 else 0

def actualOldOrdinaryEndOrderRead432(L:ℕ)(hL:0<L)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(b:Bool)(μ:Fin 4)(d:LiftVector)
    (r:ActualOldOrdinaryFineCell432 L):ℂ:=
  if b then actualOldOrdinaryEndAliasPhysicalDiff432 L hL F r μ d
  else actualOldOrdinaryEndAliasPhysical432 L F r d

def actualOldOrdinaryEndOrderConstant432(C w:ℝ)(b:Bool):ℝ:=
  2*(Real.exp (4*w)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4)*
    (if b then ((2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi)) else 1)

theorem actualOldOrdinaryEndOrderConstantNonneg432(C w:ℝ)(hC:0≤C)(hw:0≤w)(b:Bool):
    0≤actualOldOrdinaryEndOrderConstant432 C w b:=by
  unfold actualOldOrdinaryEndOrderConstant432
  split_ifs <;> positivity

theorem actualOldOrdinarySmoothEndL2ByOrder432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC:0≤C)(hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hA:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hS:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w)
    (b:Bool)(μ:Fin 4)(d:LiftVector):
    Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖actualOldOrdinaryEndOrderRead432 L hL F b μ d r‖^2)≤
      (actualOldOrdinaryEndOrderConstant432 C w b*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))*Real.sqrt L/(L:ℝ)^actualOldOrdinaryEndOrder432 b:=by
  cases b with
  | false=>
    simpa [actualOldOrdinaryEndOrderRead432,actualOldOrdinaryEndOrderConstant432,
      actualOldOrdinaryEndOrder432,mul_assoc] using
      actualOldOrdinarySmoothEndL2Base432 L j hL hodd hj F η w C hη hw hC hF hA hS d
  | true=>
    have h:=actualOldOrdinarySmoothEndL2DiffFromSingleStrip432 L j hL hodd hj F η w C hη hw hwpi hC hF μ d hA hS
    convert h using 1 <;> simp [actualOldOrdinaryEndOrderRead432,actualOldOrdinaryEndOrderConstant432,
      actualOldOrdinaryEndOrder432] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothEndL2ByOrder432
