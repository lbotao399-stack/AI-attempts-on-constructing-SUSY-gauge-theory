import Step05ActualNativeFirstSpinPrincipalPhysical432

/-! Literal original same physical first free spin frame and all six
alternating spin-pair read scalars. No independent frame or fitted pair. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
noncomputable section
def actualFirstCombinedPhysicalEnd432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(r:HistAlias s.L)(i j:Fin 4):ℂ:=
  actualOldOrdinaryHistoryCellEpLiteral432 s tail 0 i (r,j)+
  actualOldOrdinaryHistoryCellEhLiteral432 s tail 0 (r,j) i

theorem actualFirstCombinedPhysicalEndRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))(hodd:∀a∈s::tail,a.L%2=1)
    (r:HistAlias s.L)(i j:Fin 4):
    actualFirstCombinedPhysicalEnd432 s tail r i j=
      if j=i then actualFirstSpinPhysicalConstant432 s else 0:=by
  unfold actualFirstCombinedPhysicalEnd432
  rw [actualFirstSpinPhysicalParticleOrigin432 s tail hm hAd hodd,
    actualFirstSpinPhysicalHoleOrigin432 s tail hm hAd hodd]
  by_cases e:j=i
  · subst j
    by_cases hi:i.val<2
    · simp [hi,Nat.not_le.mpr hi]
    · have h : 2 ≤ i.val := by omega
      simp [hi,h]
  · simp [e]

theorem actualFirstSpinPhysicalConstantSq432(s:ActualOrdinaryHistoryStep):
    (actualFirstSpinPhysicalConstant432 s)^2=((s.L:ℂ)^3)⁻¹:=by
  have hL:0<(s.L:ℝ):=by exact_mod_cast s.hL
  have hLc:(s.L:ℂ)≠0:=by exact_mod_cast s.hL.ne'
  have hs:((Real.sqrt (s.L:ℝ):ℝ):ℂ)^2=(s.L:ℂ):=by exact_mod_cast Real.sq_sqrt hL.le
  unfold actualFirstSpinPhysicalConstant432
  rw [div_pow,hs]
  field_simp [hLc] <;> ring

theorem actualFirstPhysicalAlternatingPairRead432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hm:1≤s.J-1)
    (hAd:ActualOldOrdinarySpinAdmitted432 (s::tail))(hodd:∀a∈s::tail,a.L%2=1)
    (r₁ r₂:HistAlias s.L){i j k l:Fin 4}(hij:i<j)(hkl:k<l):
    actualFirstCombinedPhysicalEnd432 s tail r₁ i k*
      actualFirstCombinedPhysicalEnd432 s tail r₂ j l-
    actualFirstCombinedPhysicalEnd432 s tail r₁ i l*
      actualFirstCombinedPhysicalEnd432 s tail r₂ j k=
      if k=i ∧ l=j then ((s.L:ℂ)^3)⁻¹ else 0:=by
  simp only [actualFirstCombinedPhysicalEndRead432 s tail hm hAd hodd]
  have hn:¬(l=i∧k=j):=by
    rintro ⟨rfl,rfl⟩;exact (not_lt_of_ge hij.le) hkl
  have hcross :
      (if l=i then actualFirstSpinPhysicalConstant432 s else 0) *
      (if k=j then actualFirstSpinPhysicalConstant432 s else 0) = 0 := by
    by_cases a:l=i
    · have b:k≠j:=fun b=>hn ⟨a,b⟩
      simp [a,b]
    · simp [a]
  rw [hcross,sub_zero]
  by_cases hk:k=i <;> by_cases hl:l=j <;>
    simp [hk,hl,←pow_two,actualFirstSpinPhysicalConstantSq432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstCombinedPhysicalEndRead432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinPhysicalConstantSq432
#print axioms Step17Source.Occupied.Marked.actualFirstPhysicalAlternatingPairRead432
