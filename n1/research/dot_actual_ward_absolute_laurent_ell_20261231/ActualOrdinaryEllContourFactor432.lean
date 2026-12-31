import ActualOrdinaryEllAllAxesContourShift432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval

/-- Exact sign-height price of one physical lifted Fourier axis. -/
theorem actualEllHeightPrice432 (η:ℝ)(z:LiftVector)(i:Fin 4):
    actualEllFourierHeight432 η z i*(z i:ℝ)= -η*((z i).natAbs:ℝ):=by
  unfold actualEllFourierHeight432
  generalize hz:z i=n
  cases n with
  | ofNat n=>
    by_cases hn:n=0
    · simp [hn]
    · simp [show ¬(n:ℤ)<0 by omega,show (n:ℤ)≠0 by exact_mod_cast hn]
  | negSucc n=>
    simp [Int.negSucc_eq] <;> ring

theorem actualEllPartialFullPoint432 (η:ℝ)(z:LiftVector)(p:Momentum):
    actualEllPartialPoint432 η z Finset.univ p=actualOrdinaryEllShift432 η z p:=by
  funext i
  unfold actualEllPartialPoint432 actualOrdinaryEllShift432 actualEllFourierHeight432
  simp only [Finset.mem_univ,if_true]
  split <;> try split <;> push_cast <;> ring

theorem actualEllPartialEmptyPoint432 (η:ℝ)(z:LiftVector)(p:Momentum):
    actualEllPartialPoint432 η z ∅ p=(fun i=>(p i:ℂ)):=by
  funext i
  simp [actualEllPartialPoint432]

/-- The actual complex phase with all four signed heights is
the original real phase plus the physical negative exponent
sum. No imaginary sign or volume ambiguity. -/
theorem actualEllAllAxesPhase432 (η:ℝ)(z:LiftVector)(p:Momentum):
    -Complex.I*actualEllComplexDot432 (actualEllPartialPoint432 η z Finset.univ p) z=
      -Complex.I*(dotLift p z:ℂ)+
      ((-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ):=by
  unfold actualEllComplexDot432
  rw [Finset.mul_sum]
  calc
    _=∑ i:Fin 4,(-Complex.I*((p i:ℂ)*(z i:ℂ))+
      ((actualEllFourierHeight432 η z i*(z i:ℝ)):ℂ)):=by
      apply Finset.sum_congr rfl
      intro i _
      simp [actualEllPartialPoint432] <;> push_cast <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    _= -Complex.I*(dotLift p z:ℂ)+
      ((-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ):=by
      simp_rw [actualEllHeightPrice432,Finset.sum_add_distrib]
      rw [←Finset.mul_sum]
      unfold dotLift actualOrdinaryEllCoverLength432
      push_cast
      rw [Finset.mul_sum]
      ring

theorem actualEllPartialEmptyIntegrand432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η:ℝ)(z:LiftVector)(a b:HistTwo)(p:Momentum):
    actualEllPartialIntegrand432 gaugeHs row η z a b ∅ p=
      Complex.exp (-Complex.I*(dotLift p z:ℂ))*
        actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine
          row.fineRoot (fun i=>(p i:ℂ)) a b:=by
  unfold actualEllPartialIntegrand432 actualEllComplexFourier432
  rw [actualEllPartialEmptyPoint432]
  congr 2
  unfold actualEllComplexDot432 dotLift
  push_cast
  rfl

/-- Exact full contour exponential factor, multiplying the
same physical shifted ell integrand used in the bound. -/
theorem actualEllPartialFullIntegrand432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η:ℝ)(z:LiftVector)(a b:HistTwo)(p:Momentum):
    actualEllPartialIntegrand432 gaugeHs row η z a b Finset.univ p=
      (Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ)*
        actualOrdinaryEllShiftIntegrand432 gaugeHs row η z a b p:=by
  unfold actualEllPartialIntegrand432 actualEllComplexFourier432
    actualOrdinaryEllShiftIntegrand432
  rw [actualEllAllAxesPhase432,actualEllPartialFullPoint432,Complex.exp_add,
    Complex.ofReal_exp]
  ring

/-- Actual four-coordinate physical Fourier contour identity,
now derived from the literal actual periodic/analytic slice
source and actual partial-integrand integrability. No assumed
shift equality remains. -/
theorem actualOrdinaryEllShiftFromActualAnalytic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η:ℝ)(hper:ActualEllPhysicalPeriod432 gaugeHs row η)
    (hhol:ActualEllPhysicalSliceAnalytic432 gaugeHs row η)
    (hInt:∀(z:LiftVector)(a b:HistTwo)(S:Finset (Fin 4)),
      IntegrableOn (actualEllPartialIntegrand432 gaugeHs row η z a b S)
        physicalMomentumBox):
    ActualOrdinaryEllShiftIdentity432 gaugeHs row η:=by
  intro z a b
  unfold actualOrdinaryStationaryEllCoeff actualPhysicalFourierCoefficient
  unfold restrictActualRealMomentum
  have h:=actualEllAllAxesBoxShift432 gaugeHs row η hper hhol z a b (hInt z a b)
  simp_rw [actualEllPartialEmptyIntegrand432,actualEllPartialFullIntegrand432] at h
  rw [h,integral_const_mul]
  simp [Complex.mul_re]
  ring

/-- Exact actual hEll from original periodic analytic root,
literal physical shifted-box bound and integrability. No
abstract coefficient decay or shift assumption at this output. -/
theorem actualOrdinaryEllAbsFromActualAnalytic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η C:ℝ)(hη:0<η)(hC:0≤C)
    (hper:ActualEllPhysicalPeriod432 gaugeHs row η)
    (hhol:ActualEllPhysicalSliceAnalytic432 gaugeHs row η)
    (hInt:∀(z:LiftVector)(a b:HistTwo)(S:Finset (Fin 4)),
      IntegrableOn (actualEllPartialIntegrand432 gaugeHs row η z a b S)
        physicalMomentumBox)
    (hB:ActualOrdinaryEllShiftEntryBound432 gaugeHs row η C):
    ActualOrdinaryEllCoverAbsSummable432 gaugeHs row:=
  actualOrdinaryEllAbsFromShift432 gaugeHs row η C hη hC
    (actualOrdinaryEllShiftFromActualAnalytic432 gaugeHs row η hper hhol hInt) hB

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllShiftFromActualAnalytic432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllAbsFromActualAnalytic432
