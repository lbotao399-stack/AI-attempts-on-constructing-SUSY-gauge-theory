import Step05ActualNativeFirstSpinAliasPrincipal432
import Step05ActualNativeFirstSpinPrincipalProjection432

/-! The two actual selected compression coordinates at principal alias
zero. All formulas refer to the original variable AF/AG, preserving
upper/lower branches and the genuine m≥1 alias filter. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
noncomputable section

abbrev actualFirstSpinSlot432 (s:ActualOrdinaryHistoryStep) (i:Fin 4) :
    ActualOldOrdinaryFineSpin432 s.L := (histPrincipalAlias s.L s.hL,i)

def actualFirstSpinPlusCompression432 (s:ActualOrdinaryHistoryStep)
    (i:Fin 4) (hi:i.val<2) : ActualOldOrdinaryCompression432 s.L :=
  .inl ⟨actualFirstSpinSlot432 s i,hi⟩

def actualFirstSpinMinusCompression432 (s:ActualOrdinaryHistoryStep)
    (i:Fin 4) (hi : (2 : ℕ) ≤ i.val) : ActualOldOrdinaryCompression432 s.L :=
  .inr ⟨i,hi⟩

def actualFirstSpinAmp432 (s:ActualOrdinaryHistoryStep) : ℂ :=
  ((Real.sqrt (s.L:ℝ):ℝ):ℂ)⁻¹

theorem actualFirstSpinAmpNe432 (s:ActualOrdinaryHistoryStep) : actualFirstSpinAmp432 s ≠ 0 := by
  have hL : (0:ℝ)<s.L := by exact_mod_cast s.hL
  unfold actualFirstSpinAmp432
  exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 hL).ne')

theorem actualFirstSpinAmpSq432 (s:ActualOrdinaryHistoryStep) :
    actualFirstSpinAmp432 s ^ 2 = (s.L:ℂ)⁻¹ := by
  unfold actualFirstSpinAmp432
  rw [inv_pow]
  congr 1
  exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤s.L by positivity)

theorem actualFirstAFPlusRow432(s:ActualOrdinaryHistoryStep)
    (i:Fin 4)(hi:i.val<2)(q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
      (actualFirstSpinPlusCompression432 s i hi) q =
      if q=actualFirstSpinSlot432 s i then 1 else 0 := by
  simp [actualFirstSpinPlusCompression432,actualOldOrdinaryVariableAFAlias432,eq_comm]

theorem actualFirstAGPlusRow432(s:ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (i:Fin 4)(hi:i.val<2)(q:Fin 4) :
    actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
      (actualFirstSpinPlusCompression432 s i hi) q =
      if q=i then actualFirstSpinAmp432 s else 0 := by
  simp [actualFirstSpinPlusCompression432,actualFirstSpinSlot432,
    actualOldOrdinaryVariableAGAlias432,actualFirstSpinAliasAtZero432 s hm,
    actualFirstSpinAmp432,eq_comm]

theorem actualFirstAFMinusRow432(s:ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (i:Fin 4)(hi : (2 : ℕ) ≤ i.val)(q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0
      (actualFirstSpinMinusCompression432 s i hi) q =
      if q=actualFirstSpinSlot432 s i then actualFirstSpinAmp432 s else 0 := by
  rcases q with ⟨l,j⟩
  by_cases h:l=histPrincipalAlias s.L s.hL <;> by_cases e:j=i <;>
    simp [actualFirstSpinMinusCompression432,actualFirstSpinSlot432,
      actualOldOrdinaryVariableAFAlias432,actualFirstSpinAliasAtZero432 s hm,
      actualFirstSpinAmp432,h,e,eq_comm]

theorem actualFirstAGMinusRow432(s:ActualOrdinaryHistoryStep)
    (i:Fin 4)(hi : (2 : ℕ) ≤ i.val)(q:Fin 4) :
    actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0
      (actualFirstSpinMinusCompression432 s i hi) q =
      if q=i then 1 else 0 := by
  simp [actualFirstSpinMinusCompression432,actualOldOrdinaryVariableAGAlias432,eq_comm]

theorem actualFirstAGPlusColumn432(s:ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (i:Fin 4)(hi:i.val<2)(z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryVariableAGAlias432 s.L (s.J-1) 0 z i =
      if z=actualFirstSpinPlusCompression432 s i hi then actualFirstSpinAmp432 s else 0 := by
  classical
  cases z with
  | inl f =>
    by_cases h:f.val.1=histPrincipalAlias s.L s.hL <;> by_cases e:f.val.2=i
    all_goals
      simp [actualFirstSpinPlusCompression432,actualFirstSpinSlot432,
        actualOldOrdinaryVariableAGAlias432,actualFirstSpinAliasAtZero432 s hm,
        actualFirstSpinAmp432,Subtype.ext_iff,Prod.ext_iff,h,e]
  | inr g =>
    have h:g.val≠i:=by intro he; have :=g.property; rw [he] at this; omega
    simp [actualFirstSpinPlusCompression432,actualOldOrdinaryVariableAGAlias432,h]

theorem actualFirstAFMinusColumn432(s:ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (i:Fin 4)(hi : (2 : ℕ) ≤ i.val)(z:ActualOldOrdinaryCompression432 s.L) :
    actualOldOrdinaryVariableAFAlias432 s.L (s.J-1) 0 z (actualFirstSpinSlot432 s i) =
      if z=actualFirstSpinMinusCompression432 s i hi then actualFirstSpinAmp432 s else 0 := by
  classical
  cases z with
  | inl f =>
    have h:f.val≠actualFirstSpinSlot432 s i:=by
      intro he
      have he' := congrArg Prod.snd he
      have hf:=f.property
      change f.val.2.val<2 at hf
      rw [he'] at hf
      exact (Nat.not_lt.mpr hi) hf
    simp [actualFirstSpinMinusCompression432,actualOldOrdinaryVariableAFAlias432,h]
  | inr g =>
    by_cases h:g.val=i <;>
      simp [actualFirstSpinMinusCompression432,actualFirstSpinSlot432,
        actualOldOrdinaryVariableAFAlias432,actualFirstSpinAliasAtZero432 s hm,
        actualFirstSpinAmp432,Subtype.ext_iff,h]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAGPlusColumn432
#print axioms Step17Source.Occupied.Marked.actualFirstAFMinusColumn432
