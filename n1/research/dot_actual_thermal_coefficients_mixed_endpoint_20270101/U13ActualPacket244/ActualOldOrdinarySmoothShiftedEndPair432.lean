import ActualOldOrdinarySmoothEndL2ByOrder432
import ActualOldOrdinaryShiftedEndCellCauchy432
/-! Both actual smooth inherited physical ends at one common fine
endpoint, arbitrary true signed u shift. Actual cell carry partition
and true common-strip L² price give the exact L^(1−ν1−ν2) contraction,
not independent row/column absolute prices. Actual E_l alias graph
population is still explicit separate input. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinarySmoothShiftedEndPair432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:4≤j)
    (F G:HistMomentum→HistAlias L→Fin 4→ℂ)(η w C₁ C₂:ℝ)(hη:0<η)(hw:η<w)(hwpi:w≤Real.pi/2)
    (hC₁:0≤C₁)(hC₂:0≤C₂)
    (hF:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖F p l s‖≤C₁*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hG:∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias L)(s:Fin 4),
      ‖G p l s‖≤C₂*Real.sqrt L*actualHistAliasWeight432 L j l)
    (hAF:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L F r) (actualHistoryComplexBox432 w))
    (hSF:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L F r) w)
    (hAG:∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 L G r) (actualHistoryComplexBox432 w))
    (hSG:∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 L G r) w)
    (b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(d u:LiftVector):
    (∑r:ActualOldOrdinaryFineCell432 L,
      ‖actualOldOrdinaryEndOrderRead432 L hL F b₁ μ₁ d r‖*
      ‖actualOldOrdinaryEndOrderRead432 L hL G b₂ μ₂ (d+actualOldOrdinaryFineShiftCarry432 L r.1 u)
        (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖)≤
      (actualOldOrdinaryEndOrderConstant432 C₁ w b₁*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))*
      (∑b:Fin 4→Bool,actualOldOrdinaryEndOrderConstant432 C₂ w b₂*
        Real.exp (-η*(actualOrdinaryEllCoverLength432 (d+actualOldOrdinaryCarryFromChoice432 L u b):ℝ)))*
      (L:ℝ)/(L:ℝ)^(actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂):=by
  have hw0:0≤w:=by linarith
  exact actualOldOrdinaryShiftedEndCellScale432 L hL u d
    (actualOldOrdinaryEndOrder432 b₁) (actualOldOrdinaryEndOrder432 b₂)
    (actualOldOrdinaryEndOrderRead432 L hL F b₁ μ₁ d)
    (fun q=>actualOldOrdinaryEndOrderRead432 L hL G b₂ μ₂ q)
    (actualOldOrdinaryEndOrderConstant432 C₁ w b₁*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))
    (fun q=>actualOldOrdinaryEndOrderConstant432 C₂ w b₂*Real.exp (-η*(actualOrdinaryEllCoverLength432 q:ℝ)))
    (mul_nonneg (actualOldOrdinaryEndOrderConstantNonneg432 C₁ w hC₁ hw0 b₁) (Real.exp_pos _).le)
    (fun _=>mul_nonneg (actualOldOrdinaryEndOrderConstantNonneg432 C₂ w hC₂ hw0 b₂) (Real.exp_pos _).le)
    (actualOldOrdinarySmoothEndL2ByOrder432 L j hL hodd hj F η w C₁ hη hw hwpi hC₁ hF hAF hSF b₁ μ₁ d)
    (fun q=>actualOldOrdinarySmoothEndL2ByOrder432 L j hL hodd hj G η w C₂ hη hw hwpi hC₂ hG hAG hSG b₂ μ₂ q)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinarySmoothShiftedEndPair432
