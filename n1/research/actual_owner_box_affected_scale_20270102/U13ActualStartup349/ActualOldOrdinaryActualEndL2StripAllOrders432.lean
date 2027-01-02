import ActualOldOrdinaryAliasCellL2Envelope432
import ActualOldOrdinaryRegularEndAxisMomentUniform432
import ActualOldOrdinaryActualEndAliasPhysicalUniform432
/-! Actual uniform physical cell symbol value and true fine
difference L² on one strip, all m≥1 including startup.
Root exact same alias bank and seam; reflection preserves
alias weight and the chosen absolute offset moment. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1800000

theorem actualOldOrdinaryActualEndL2StripAllOrders432(J:ℕ):
    ∃w K0 K1:ℝ,0<w ∧ 0≤K0 ∧ 0≤K1 ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(particle:Bool),
      let F:=actualOldOrdinaryActualEndAlias432 s tail j particle
      (∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 s.L F r) (actualHistoryComplexBox432 w)) ∧
      (∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 s.L F r) w) ∧
      (∀p∈actualHistoryComplexBox432 w,∀μ:Fin 4,
        Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,‖actualOldOrdinaryEndAliasSymbol432 s.L F r p‖^2)≤K0*Real.sqrt s.L ∧
        Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,
          ‖actualOldOrdinaryEndAliasDifferenceSymbol432 s.L s.hL F r μ p‖^2)≤K1/Real.sqrt s.L):=by
  obtain ⟨wA,D,hwA,hwπ,hD,hA⟩:=actualOldOrdinaryActualEndAliasPhysicalUniform432 J
  obtain ⟨wM,R,hwM,hR,hM⟩:=actualOldOrdinaryRegularEndAxisMomentUniform432 J
  let w:=min wA wM
  let S:ℝ:=(∑' z:ℤ,actualHistIntegerWeight432 z)^4
  let M:ℝ:=(2+Real.exp w)*(3*Real.pi/2+w+2*Real.pi)
  let K0:=2*Real.exp (4*w)*D*Real.sqrt S
  let K1:=2*Real.exp (4*w)*M*R*Real.sqrt S
  have hw:0<w:=lt_min hwA hwM
  have hwa:w≤wA:=min_le_left _ _
  have hwm:w≤wM:=min_le_right _ _
  have hS:0≤S:=by dsimp [S];positivity
  have hM0:0≤M:=by dsimp [M];positivity
  have hK0:0≤K0:=by dsimp only [K0];positivity
  have hK1:0≤K1:=by dsimp only [K1];positivity
  have hsubA(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):p∈actualHistoryComplexBox432 wA:=by
    intro i;exact ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hwa⟩
  have hsubM(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):p∈actualHistoryComplexBox432 wM:=by
    intro i;exact ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hwm⟩
  refine ⟨w,K0,K1,hw,hK0,hK1,?_⟩
  intro s tail hJ hAd hm hodd j particle
  let F:=actualOldOrdinaryActualEndAlias432 s tail j particle
  have hL:=hodd s (List.mem_cons_self ..)
  have hh:=hA s tail hJ hAd hm hodd j particle
  have hAn(r):DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 s.L F r) (actualHistoryComplexBox432 w):=
    (hh.2.1 r).mono (fun p hp=>hsubA p hp)
  have hSe(r):ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 s.L F r) w:=by
    intro p axis hp hp'
    exact hh.2.2 r p axis (hsubA p hp) (hsubA _ hp')
  refine ⟨hAn,hSe,?_⟩
  intro p hp μ
  have hx(i:Fin 4):|(p i).re|≤3*Real.pi/2:=by
    have zz:=(hp i).1
    linarith
  have hy(i:Fin 4):|(p i).im|≤w:=(hp i).2.le
  have hF(l:HistAlias s.L)(k:Fin 4):‖F p l k‖≤D*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l:=
    hh.1 p (hsubA p hp) l k
  have hMom(l:HistAlias s.L)(k ν:Fin 4):
      (1+|actualHistAliasRealOffset432 s.L l ν|)*‖F p l k‖≤
        R*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l:=by
    cases particle with
    | false=>exact (hM s tail hJ hAd hm hodd j l k ν p (hsubM p hp)).1
    | true=>
      have h0:=(hM s tail hJ hAd hm hodd j (actualOldOrdinaryAliasReflect432 s.L l) k ν (-p)
        (actualOldOrdinaryComplexBoxNeg432 wM p (hsubM p hp))).2
      have hRfl:actualHistAliasRealOffset432 s.L (actualOldOrdinaryAliasReflect432 s.L l) ν=
        -actualHistAliasRealOffset432 s.L l ν:=by
        unfold actualHistAliasRealOffset432
        rw [actualOldOrdinaryAliasReflectOffset432 s.L hL,Int.cast_neg]
      rw [hRfl,abs_neg,actualOldOrdinaryAliasWeightReflect432 s.L (s.J-1) hL l] at h0
      exact h0
  exact actualOldOrdinaryEndAliasL2OnBox432 s.L (s.J-1) s.hL hL hm F p w D R hw.le hD hR hx hy hF hMom μ
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndL2StripAllOrders432
