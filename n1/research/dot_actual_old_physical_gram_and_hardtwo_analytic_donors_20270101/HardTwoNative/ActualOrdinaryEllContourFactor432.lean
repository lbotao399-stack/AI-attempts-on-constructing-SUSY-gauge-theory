import ActualOrdinaryEllAllAxesContourShift432
import ActualOrdinaryEllLiteralCoefficientCore432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval

/-- Exact sign-height price of one physical lifted Fourier axis. -/
theorem actualEllHeightPrice432 (η:ℝ)(z:LiftVector)(i:Fin 4):
    actualEllFourierHeight432 η z i*(z i:ℝ)= -η*((z i).natAbs:ℝ):=by
  by_cases hn:z i<0
  · have hnat : ((z i).natAbs:ℝ)=-(z i:ℝ) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun n:ℤ=>(n:ℝ)) (Int.ofNat_natAbs_of_nonpos hn.le)
    simp only [actualEllFourierHeight432,if_pos hn,hnat]
    ring
  · have hnat : ((z i).natAbs:ℝ)=(z i:ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n:ℤ=>(n:ℝ)) (Int.natAbs_of_nonneg (le_of_not_gt hn))
    by_cases hz:z i=0
    · simp [actualEllFourierHeight432,hz]
    · simp only [actualEllFourierHeight432,if_neg hn,if_neg hz,hnat]
      ring

theorem actualEllPartialFullPoint432 (η:ℝ)(z:LiftVector)(p:Momentum):
    actualEllPartialPoint432 η z Finset.univ p=actualOrdinaryEllShift432 η z p:=by
  funext i
  unfold actualEllPartialPoint432 actualOrdinaryEllShift432 actualEllFourierHeight432
  simp only [Finset.mem_univ,if_true]
  by_cases hn:z i<0 <;> by_cases hz:z i=0 <;> simp [hn,hz,Complex.ofReal_mul,Complex.ofReal_neg] <;> ring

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
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i:Fin 4,-Complex.I*((p i:ℂ)*(z i:ℂ))) = -Complex.I*(dotLift p z:ℂ) := by
        unfold dotLift
        push_cast
        rw [Finset.mul_sum]
      have h2 : (∑ i:Fin 4,((actualEllFourierHeight432 η z i*(z i:ℝ)):ℂ)) = ((-η*(actualOrdinaryEllCoverLength432 z:ℝ)):ℂ) := by
        rw [show (∑ i:Fin 4,((actualEllFourierHeight432 η z i*(z i:ℝ)):ℂ)) = ∑ i:Fin 4,((-η*((z i).natAbs:ℝ)):ℂ) from Finset.sum_congr rfl (fun i _=>by simpa only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_intCast,Complex.ofReal_natCast] using congrArg Complex.ofReal (actualEllHeightPrice432 η z i))]
        unfold actualOrdinaryEllCoverLength432
        push_cast
        rw [Finset.mul_sum]
      rw [h1,h2]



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
  push_cast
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
  let v:ℂ:=((1/(2*Real.pi)^4:ℝ):ℂ)
  let c:ℝ:=Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
  let I:ℂ:=∫p in physicalMomentumBox,actualOrdinaryEllShiftIntegrand432 gaugeHs row η z a b p
  change (v*((c:ℂ)*I)).re=c*(v*I).re
  rw [show v*((c:ℂ)*I)=(c:ℂ)*(v*I) by ring]
  simp [Complex.mul_re]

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
