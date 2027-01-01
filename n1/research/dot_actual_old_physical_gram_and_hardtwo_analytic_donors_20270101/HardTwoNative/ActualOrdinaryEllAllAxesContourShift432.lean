import ActualPeriodicFourierHorizontalShift432
import ActualPhysicalFourierBoxFubini432
import ActualAnalyticLaurentLiftContour432
import ActualOrdinaryPositiveRowsSymbol432

set_option maxRecDepth 4096
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators Interval Topology

/-- True signed shift height on each actual lifted physical
integer exponent. Zero exponent has no imaginary displacement. -/
def actualEllFourierHeight432 (η:ℝ)(z:LiftVector)(i:Fin 4):ℝ:=
  -η*(if z i<0 then -1 else if z i=0 then 0 else 1)

/-- Partial actual contour shift of the four independent physical
momentum axes. S records only axes already shifted, not a new law. -/
def actualEllPartialPoint432 (η:ℝ)(z:LiftVector)(S:Finset (Fin 4))
    (p:Momentum):HistMomentum:=
  fun i=>(p i:ℂ)+(if i∈S then (actualEllFourierHeight432 η z i:ℂ) else 0)*Complex.I

def actualEllComplexDot432 (p:HistMomentum)(z:LiftVector):ℂ:=
  ∑ i,p i*(z i:ℂ)

/-- Original literal complex Fourier integrand, containing the
true actual positive ell contour-root symbol. -/
def actualEllComplexFourier432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(z:LiftVector)(a b:HistTwo)(p:HistMomentum):ℂ:=
  Complex.exp (-Complex.I*actualEllComplexDot432 p z)*
    actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine
      row.fineRoot p a b

def actualEllPartialIntegrand432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(η:ℝ)(z:LiftVector)(a b:HistTwo)
    (S:Finset (Fin 4))(p:Momentum):ℂ:=
  actualEllComplexFourier432 gaugeHs row z a b (actualEllPartialPoint432 η z S p)

/-- The true actual cumulative positive ell symbol has integer
physical reciprocal momentum period in each coordinate. This
is specialized to the literal symbol, not an arbitrary fitted
Fourier coefficient. -/
def ActualEllPhysicalPeriod432 (gaugeHs:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(η:ℝ):Prop:=
  ∀(z:LiftVector)(S:Finset (Fin 4))(i:Fin 4),i∉S→
    ∀y∈actualFourierRestBox432,∀v∈uIcc 0 (actualEllFourierHeight432 η z i),
      let base:=actualEllPartialPoint432 η z S (i.insertNth 0 y)
      actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine row.fineRoot
        (Function.update base i ((Real.pi:ℂ)+(v:ℂ)*Complex.I))=
      actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine row.fineRoot
        (Function.update base i ((-Real.pi:ℝ)+(v:ℂ)*Complex.I))

theorem actualEllComplexDotUpdate432 (p:HistMomentum)(z:LiftVector)(i:Fin 4)(d:ℂ):
    actualEllComplexDot432 (Function.update p i (p i+d)) z=
      actualEllComplexDot432 p z+d*(z i:ℂ):=by
  have h:Function.update p i (p i+d)=
      fun j=>p j+if j=i then d else 0:=by
    funext j
    by_cases hj:j=i <;> simp [hj]
  rw [h]
  unfold actualEllComplexDot432
  simp_rw [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  simp

theorem actualEllComplexFourierPeriod432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (z:LiftVector)(a b:HistTwo)(p:HistMomentum)(i:Fin 4)
    (hp:actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine row.fineRoot
      (Function.update p i (p i+(2*Real.pi:ℂ)))=
      actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine row.fineRoot p):
    actualEllComplexFourier432 gaugeHs row z a b
      (Function.update p i (p i+(2*Real.pi:ℂ)))=
      actualEllComplexFourier432 gaugeHs row z a b p:=by
  unfold actualEllComplexFourier432
  rw [hp,actualEllComplexDotUpdate432,mul_add,Complex.exp_add]
  have h:-Complex.I*((2*Real.pi:ℂ)*(z i:ℂ))=
      ((-(z i):ℤ):ℂ)*(2*Real.pi*Complex.I):=by push_cast; ring
  rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Same partial point changing the real i-coordinate, when i
has not yet shifted. Exact insertNth on the true physical box. -/
theorem actualEllPartialPointInsert432
    (η:ℝ)(z:LiftVector)(S:Finset (Fin 4))(i:Fin 4)(hi:i∉S)
    (y:Fin 3→ℝ)(x:ℝ):
    actualEllPartialPoint432 η z S (i.insertNth x y)=
      Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i (x:ℂ):=by
  funext j
  by_cases hj:j=i
  · subst j
    simp [actualEllPartialPoint432,hi,Fin.insertNth_apply_same]
  · obtain ⟨r,rfl⟩:=Fin.exists_succAbove_eq hj
    simp [actualEllPartialPoint432,Fin.succAbove_ne,Fin.insertNth_apply_succAbove]

theorem actualEllPartialPointShiftInsert432
    (η:ℝ)(z:LiftVector)(S:Finset (Fin 4))(i:Fin 4)(hi:i∉S)
    (y:Fin 3→ℝ)(x:ℝ):
    actualEllPartialPoint432 η z (insert i S) (i.insertNth x y)=
      Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i
        ((x:ℂ)+(actualEllFourierHeight432 η z i:ℂ)*Complex.I):=by
  funext j
  by_cases hj:j=i
  · subst j
    simp [actualEllPartialPoint432,Fin.insertNth_apply_same]
  · obtain ⟨r,rfl⟩:=Fin.exists_succAbove_eq hj
    simp [actualEllPartialPoint432,Fin.succAbove_ne,Fin.insertNth_apply_succAbove]

/-- Actual genuine analytic slice receipt on the original
positive ell contour symbol, multiplied by its true entire
integer Fourier phase. No assumed contour shift itself. -/
def ActualEllPhysicalSliceAnalytic432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(η:ℝ):Prop:=
  ∀(z:LiftVector)(a b:HistTwo)(S:Finset (Fin 4))(i:Fin 4),i∉S→
    ∀y∈actualFourierRestBox432,
      DifferentiableOn ℂ
        (fun w=>actualEllComplexFourier432 gaugeHs row z a b
          (Function.update (actualEllPartialPoint432 η z S (i.insertNth 0 y)) i w))
        (uIcc (-Real.pi) Real.pi ×ℂ uIcc 0 (actualEllFourierHeight432 η z i))

/-- Exact original one-axis actual Fourier shift over the full
physical box by one Cauchy rectangle and true Fubini. Only
actual source periodicity, slice complex differentiability and
integrability of the actual partial shifted integrands enter. -/
theorem actualEllOneAxisBoxShift432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(η:ℝ)
    (hper:ActualEllPhysicalPeriod432 gaugeHs row η)
    (hhol:ActualEllPhysicalSliceAnalytic432 gaugeHs row η)
    (z:LiftVector)(a b:HistTwo)(S:Finset (Fin 4))(i:Fin 4)(hi:i∉S)
    (hInt:∀T:Finset (Fin 4),IntegrableOn
      (actualEllPartialIntegrand432 gaugeHs row η z a b T) physicalMomentumBox):
    (∫ p in physicalMomentumBox,actualEllPartialIntegrand432 gaugeHs row η z a b S p)=
      ∫ p in physicalMomentumBox,
        actualEllPartialIntegrand432 gaugeHs row η z a b (insert i S) p:=by
  apply actualPhysicalFourierBoxSliceShift432 _ _ (hInt S) (hInt (insert i S)) i
  intro y hy
  let base:=actualEllPartialPoint432 η z S (i.insertNth 0 y)
  let F:=fun w=>actualEllComplexFourier432 gaugeHs row z a b (Function.update base i w)
  have hSide (v:ℝ)(hv:v∈uIcc 0 (actualEllFourierHeight432 η z i)):F ((Real.pi:ℂ)+(v:ℂ)*Complex.I)=
      F ((-Real.pi:ℝ)+(v:ℂ)*Complex.I):=by
    have h:(Real.pi:ℂ)+(v:ℂ)*Complex.I=
      ((-Real.pi:ℝ)+(v:ℂ)*Complex.I)+(2*Real.pi:ℂ):=by push_cast; ring
    rw [h]
    unfold F
    have hh:Function.update base i
        (((-Real.pi:ℝ)+(v:ℂ)*Complex.I)+(2*Real.pi:ℂ))=
      Function.update (Function.update base i ((-Real.pi:ℝ)+(v:ℂ)*Complex.I)) i
        ((Function.update base i ((-Real.pi:ℝ)+(v:ℂ)*Complex.I)) i+(2*Real.pi:ℂ)):=by
      funext j
      by_cases hj:j=i <;> simp [hj]
    rw [hh]
    apply actualEllComplexFourierPeriod432
    rw [←hh,←h]
    exact hper z S i hi y hy v hv
  have h:=actualPeriodicFourierHorizontalShift432 F (-Real.pi) Real.pi 0
    (actualEllFourierHeight432 η z i) (hhol z a b S i hi y hy) hSide
  calc
    _ = ∫x in -Real.pi..Real.pi,F (x:ℂ):=by
      apply intervalIntegral.integral_congr
      intro x hx
      unfold actualEllPartialIntegrand432 F base
      exact congrArg (actualEllComplexFourier432 gaugeHs row z a b) (actualEllPartialPointInsert432 η z S i hi y x)
    _ = ∫x in -Real.pi..Real.pi,F ((x:ℂ)+(actualEllFourierHeight432 η z i:ℂ)*Complex.I):=by
      convert h using 1 <;> simp
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x hx
      unfold actualEllPartialIntegrand432 F base
      exact congrArg (actualEllComplexFourier432 gaugeHs row z a b) (actualEllPartialPointShiftInsert432 η z S i hi y x).symm

/-- Exact four independent Cauchy rectangle shifts. The same
literal physical Fourier integrand is continued on actual
subset of already shifted axes, no new covariance. -/
theorem actualEllAllAxesBoxShift432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(η:ℝ)
    (hper:ActualEllPhysicalPeriod432 gaugeHs row η)
    (hhol:ActualEllPhysicalSliceAnalytic432 gaugeHs row η)
    (z:LiftVector)(a b:HistTwo)
    (hInt:∀T:Finset (Fin 4),IntegrableOn
      (actualEllPartialIntegrand432 gaugeHs row η z a b T) physicalMomentumBox):
    (∫ p in physicalMomentumBox,actualEllPartialIntegrand432 gaugeHs row η z a b ∅ p)=
      ∫ p in physicalMomentumBox,actualEllPartialIntegrand432 gaugeHs row η z a b Finset.univ p:=by
  have h:∀S:Finset (Fin 4),
      (∫ p in physicalMomentumBox,actualEllPartialIntegrand432 gaugeHs row η z a b ∅ p)=
       ∫ p in physicalMomentumBox,actualEllPartialIntegrand432 gaugeHs row η z a b S p:=by
    intro S
    induction S using Finset.induction_on with
    | empty=>rfl
    | insert i S hi ih=>
      exact ih.trans (actualEllOneAxisBoxShift432 gaugeHs row η hper hhol z a b S i hi hInt)
  exact h Finset.univ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualEllAllAxesBoxShift432
