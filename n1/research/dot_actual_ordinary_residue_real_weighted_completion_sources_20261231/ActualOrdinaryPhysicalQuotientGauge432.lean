import ActualOrdinaryPhysicalL0AliasRead432
import ActualHistoryNormalizedAliasDenominator432
import ActualHistoryPrincipalCommonLower432

/-! Exact actual ordinary fibre quotient representative.
High alias longitudinal parts are removed using their true
nonzero fine Δ. The coarse frame is eliminated by the actual
principal sample b0 instead of dividing by the principal q0.
This remains valid at harmonic p=0. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualOrdinaryQuotientHighPotential432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(l:HistAlias step.L):ℂ:=
  (∑i:Fin 4,histQstar (histAliasMomentum step.L p l) i*a l i)/
    histDelta (histAliasMomentum step.L p l)

def actualOrdinaryQuotientBox432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L):ℂ:=histBox step.L (histAliasMomentum step.L p l)^step.J

theorem actualOrdinaryPrincipalAliasMomentum432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):
    histAliasMomentum step.L p (histPrincipalAlias step.L step.hL)=histScale step.L p:=by
  funext i
  simp [histAliasMomentum,histPrincipalAlias,histScale]

theorem actualOrdinaryQuotientPrincipalBoxNonzero432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualOrdinaryQuotientBox432 step p (histPrincipalAlias step.L step.hL)≠0:=by
  unfold actualOrdinaryQuotientBox432
  rw [actualOrdinaryPrincipalAliasMomentum432]
  apply pow_ne_zero
  intro hz
  have h:=actualHistPrincipalCommonBoxLower432 step.L step.hL p hr hx
  rw [hz,norm_zero] at h
  unfold actualHistPrincipalLineLowerConst432 at h
  have hp:0<(2/(3*Real.pi):ℝ)^4:=by positivity
  linarith

theorem actualOrdinaryQuotientHighDeltaNonzero432
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
    histDelta (histAliasMomentum step.L p l)≠0:=by
  have h:=actualHistNormalizedAliasDenominator432 1 step.L (by decide) hOdd p l hl hx
    (by intro i; rw [hr i,abs_zero]; norm_num)
  simp [histScale] at h
  intro hz
  rw [hz,norm_zero] at h
  have hp:0<(1+actualHistAliasSquare432 step.L l)/(288*(step.L:ℝ)^2):=by
    unfold actualHistAliasSquare432
    positivity
  linarith

def actualOrdinaryQuotientPotential432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(l:HistAlias step.L):ℂ:=
  if l=histPrincipalAlias step.L step.hL then
    (χ-∑k∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      actualOrdinaryQuotientBox432 step p k*actualOrdinaryQuotientHighPotential432 step p a k)/
      actualOrdinaryQuotientBox432 step p l
  else actualOrdinaryQuotientHighPotential432 step p a l

def actualOrdinaryQuotientFine432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(l:HistAlias step.L)(i:Fin 4):ℂ:=
  a l i-histQ (histAliasMomentum step.L p l) i*
    actualOrdinaryQuotientPotential432 step p a χ l

def actualOrdinaryQuotientCoarse432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):ℂ:=
  χ-∑l:HistAlias step.L,
    actualOrdinaryQuotientBox432 step p l*actualOrdinaryQuotientPotential432 step p a χ l

theorem actualOrdinaryQuotientCoarseZero432
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualOrdinaryQuotientCoarse432 step p a χ=0:=by
  classical
  let l0:=histPrincipalAlias step.L step.hL
  let b:=actualOrdinaryQuotientBox432 step p
  have hb:b l0≠0:=actualOrdinaryQuotientPrincipalBoxNonzero432 step p hr hx
  unfold actualOrdinaryQuotientCoarse432
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ l0)]
  simp only [actualOrdinaryQuotientPotential432,if_pos (show l0=histPrincipalAlias step.L step.hL from rfl)]
  have he:∀l∈Finset.univ.erase l0,
      (if l=histPrincipalAlias step.L step.hL then
        (χ-∑k∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
          actualOrdinaryQuotientBox432 step p k*actualOrdinaryQuotientHighPotential432 step p a k)/
          actualOrdinaryQuotientBox432 step p l
        else actualOrdinaryQuotientHighPotential432 step p a l)=
      actualOrdinaryQuotientHighPotential432 step p a l:=by
    intro l hl
    exact if_neg (Finset.mem_erase.mp hl).1
  simp_rw [Finset.sum_congr rfl (fun l hl=>congrArg (fun z=>actualOrdinaryQuotientBox432 step p l*z) (he l hl))]
  change χ-(b l0*((χ-∑k∈Finset.univ.erase l0,b k*actualOrdinaryQuotientHighPotential432 step p a k)/b l0)+
    ∑k∈Finset.univ.erase l0,b k*actualOrdinaryQuotientHighPotential432 step p a k)=0
  field_simp [hb] <;> ring

theorem actualOrdinaryQuotientHighTransverse432
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)
    (hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2)
    (l:HistAlias step.L)(hl:l≠histPrincipalAlias step.L step.hL):
    (∑i:Fin 4,histQstar (histAliasMomentum step.L p l) i*
      actualOrdinaryQuotientFine432 step p a χ l i)=0:=by
  let k:=histAliasMomentum step.L p l
  have hd:histDelta k≠0:=actualOrdinaryQuotientHighDeltaNonzero432 step hOdd p hr hx l hl
  unfold actualOrdinaryQuotientFine432 actualOrdinaryQuotientPotential432 actualOrdinaryQuotientHighPotential432
  simp only [if_neg hl,mul_sub,←mul_assoc,Finset.sum_sub_distrib,←Finset.sum_mul]
  have hDelta:(∑i:Fin 4,histQstar k i*histQ k i)=histDelta k:=by
    unfold histDelta
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hDelta]
  field_simp [hd] <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientCoarseZero432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientHighTransverse432
