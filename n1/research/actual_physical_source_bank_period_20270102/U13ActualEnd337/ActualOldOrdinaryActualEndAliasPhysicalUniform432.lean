import ActualOldOrdinaryEndAliasPhysicalAnalytic432
import ActualOldOrdinaryRegularEndPhysicalUniformSeam432
/-! Genuine actual positive-phase end banks, hole direct and particle
opposite alias/momentum row. One fixed-J strip, price and actual
physical summed seam before all admitted periods. This supplies
the inherited both-end smooth Fourier and Cauchy receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1300000

def actualOldOrdinaryActualEndAlias432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(j:Fin 4)(particle:Bool):
    HistMomentum→HistAlias s.L→Fin 4→ℂ:=
  if particle then actualOldOrdinaryParticleReflectedAlias432 s.L
    (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j)
  else actualOldOrdinaryHistoryRegularHoleAlias432 s tail j

theorem actualOldOrdinaryActualEndAliasPhysicalUniform432(J:ℕ):
    ∃w D:ℝ,0<w ∧ w≤Real.pi/2 ∧ 0≤D ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(particle:Bool),
      let F:=actualOldOrdinaryActualEndAlias432 s tail j particle
      (∀(p:HistMomentum),p∈actualHistoryComplexBox432 w→∀(l:HistAlias s.L)(k:Fin 4),
        ‖F p l k‖≤D*Real.sqrt s.L*actualHistAliasWeight432 s.L (s.J-1) l) ∧
      (∀r,DifferentiableOn ℂ (actualOldOrdinaryEndAliasSymbol432 s.L F r) (actualHistoryComplexBox432 w)) ∧
      (∀r,ActualPhysicalScalarLocalSeam432 (actualOldOrdinaryEndAliasSymbol432 s.L F r) w):=by
  obtain ⟨wA,D,hwA,hD,hA⟩:=actualOldOrdinaryRegularEndAliasUniformStrip432 J
  obtain ⟨wS,hwS,hS⟩:=actualOldOrdinaryRegularEndPhysicalUniformSeam432 J
  let w:=min (Real.pi/2) (min wA wS)
  have hw:0<w:=lt_min (by positivity) (lt_min hwA hwS)
  have hwpi:w≤Real.pi/2:=min_le_left _ _
  have hwA':w≤wA:=(min_le_right _ _).trans (min_le_left _ _)
  have hwS':w≤wS:=(min_le_right _ _).trans (min_le_right _ _)
  have hsubA(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):p∈actualHistoryComplexBox432 wA:=by
    intro i;exact ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hwA'⟩
  have hsubS(p:HistMomentum)(hp:p∈actualHistoryComplexBox432 w):p∈actualHistoryComplexBox432 wS:=by
    intro i;exact ⟨lt_of_lt_of_le (hp i).1 (by linarith),lt_of_lt_of_le (hp i).2 hwS'⟩
  refine ⟨w,D,hw,hwpi,hD,?_⟩
  intro s tail hJ hAd hm hodd j particle
  have hL:=hodd s (List.mem_cons_self ..)
  cases particle with
  | false=>
    dsimp only [actualOldOrdinaryActualEndAlias432,Bool.false_eq_true,if_false]
    refine ⟨?_,?_,?_⟩
    · intro p hp l k
      exact (hA s tail hJ hAd hm hodd j l k p (hsubA p hp)).2.2.1
    · intro r p hp
      exact (actualOldOrdinaryPhysicalAliasSymbolDifferentiable432 _ _ r p
        (fun l=>(hA s tail hJ hAd hm hodd j l r.2 p (hsubA p hp)).1)).differentiableWithinAt
    · intro r p axis hp hp'
      exact (hS s tail hJ hAd hm hodd j r).1 p axis (hsubS p hp) (hsubS _ hp')
  | true=>
    dsimp only [actualOldOrdinaryActualEndAlias432,if_true]
    refine ⟨?_,?_,?_⟩
    · intro p hp l k
      have hh:=
        (hA s tail hJ hAd hm hodd j (actualOldOrdinaryAliasReflect432 s.L l) k (-p)
          (actualOldOrdinaryComplexBoxNeg432 wA p (hsubA p hp))).2.2.2
      change ‖actualOldOrdinaryParticleReflectedAlias432 s.L (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j) p l k‖≤_
      simpa only [actualOldOrdinaryParticleReflectedAlias432,actualOldOrdinaryAliasWeightReflect432 s.L (s.J-1) hL l] using hh
    · intro r p hp
      apply DifferentiableAt.differentiableWithinAt
      apply actualOldOrdinaryPhysicalAliasSymbolDifferentiable432
      intro l
      exact actualOldOrdinaryParticleReflectedAliasDifferentiable432 s.L
        (actualOldOrdinaryHistoryRegularParticleRowAlias432 s tail j) p l r.2
        (hA s tail hJ hAd hm hodd j (actualOldOrdinaryAliasReflect432 s.L l) r.2 (-p)
          (actualOldOrdinaryComplexBoxNeg432 wA p (hsubA p hp))).2.1
    · intro r p axis hp hp'
      exact (hS s tail hJ hAd hm hodd j r).2 p axis (hsubS p hp) (hsubS _ hp')
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndAliasPhysicalUniform432
