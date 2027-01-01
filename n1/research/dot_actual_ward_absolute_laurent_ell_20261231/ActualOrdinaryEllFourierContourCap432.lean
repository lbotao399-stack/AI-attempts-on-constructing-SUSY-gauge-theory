import ActualOrdinaryEllCoverDecay432
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open MeasureTheory
open scoped BigOperators Matrix

/-- Actual Fourier contour direction, four physical momentum
coordinates, sign opposite each lifted exponent. -/
def actualOrdinaryEllShift432 (η:ℝ)(z:LiftVector)(p:Momentum):HistMomentum:=
  fun μ=>(p μ:ℂ)-Complex.I*(η:ℂ)*
    (if z μ<0 then -1 else if z μ=0 then 0 else 1)

def actualOrdinaryEllShiftIntegrand432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η:ℝ)(z:LiftVector)(a b:HistTwo)(p:Momentum):ℂ:=
  Complex.exp (-Complex.I*(dotLift p z:ℂ))*
    actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine
      row.fineRoot (actualOrdinaryEllShift432 η z p) a b

theorem actualOrdinaryEllBoxEq432:
    physicalMomentumBox=Set.Icc (fun _ : Fin 4=>-Real.pi) (fun _ : Fin 4=>Real.pi):=by
  ext p
  constructor
  · intro hp
    exact ⟨fun i=>(hp i).1,fun i=>(hp i).2⟩
  · intro hp i
    exact ⟨hp.1 i,hp.2 i⟩

theorem actualOrdinaryEllBoxVolume432:
    (volume physicalMomentumBox).toReal=(2*Real.pi)^4:=by
  rw [actualOrdinaryEllBoxEq432,Real.volume_Icc_pi_toReal]
  · simp [Finset.prod_const]
    ring
  · intro i
    linarith [Real.pi_pos]

theorem actualOrdinaryEllBoxFinite432:
    volume physicalMomentumBox<⊤:=by
  rw [actualOrdinaryEllBoxEq432,Real.volume_Icc_pi]
  simp [Finset.prod_const]

/-- Literal four-axis contour-shift identity for the existing
actual Fourier coefficient. The analytic periodic contour proof
must be supplied for the actual positive ell root, not inferred
from the integral bound. -/
def ActualOrdinaryEllShiftIdentity432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(η:ℝ):Prop:=
  ∀(z:LiftVector)(a b:HistTwo),
    actualOrdinaryStationaryEllCoeff gaugeHs row z a b=
      Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))*
        ((((1/(2*Real.pi)^4:ℝ):ℂ)*
          ∫ p in physicalMomentumBox,
            actualOrdinaryEllShiftIntegrand432 gaugeHs row η z a b p)).re

/-- True uniform entry norm on the actual shifted contours of
the literal same cumulative positive ell symbol. -/
def ActualOrdinaryEllShiftEntryBound432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(η C:ℝ):Prop:=
  ∀(z:LiftVector)(a b:HistTwo)(p:Momentum),p∈physicalMomentumBox→
    ‖actualEllSymbol (actualDiagonalHistory gaugeHs) row.σfine row.cdfine
      row.fineRoot (actualOrdinaryEllShift432 η z p) a b‖≤C

theorem actualOrdinaryEllShiftNorm432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η C:ℝ)(hB:ActualOrdinaryEllShiftEntryBound432 gaugeHs row η C)
    (z:LiftVector)(a b:HistTwo)(p:Momentum)(hp:p∈physicalMomentumBox):
    ‖actualOrdinaryEllShiftIntegrand432 gaugeHs row η z a b p‖≤C:=by
  unfold actualOrdinaryEllShiftIntegrand432
  rw [norm_mul,Complex.norm_exp]
  have hphase:(-Complex.I*(dotLift p z:ℂ)).re=0:=by simp [Complex.mul_re]
  rw [hphase,Real.exp_zero,one_mul]
  exact hB z a b p hp

/-- Actual normalized integral coefficient estimate. No abstract
array cap permitted in this proof: original four-axis physical
box, true shifted ell symbol, literal exponential phase. -/
theorem actualOrdinaryEllDecayFromShift432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η C:ℝ)(hC:0≤C)
    (hShift:ActualOrdinaryEllShiftIdentity432 gaugeHs row η)
    (hB:ActualOrdinaryEllShiftEntryBound432 gaugeHs row η C)
    (z:LiftVector)(a b:HistTwo):
    |actualOrdinaryStationaryEllCoeff gaugeHs row z a b|≤
      C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  let F:=actualOrdinaryEllShiftIntegrand432 gaugeHs row η z a b
  let V:ℝ:=(2*Real.pi)^4
  have hV:0<V:=by dsimp [V]; positivity
  have hi:‖∫ p in physicalMomentumBox,F p‖≤C*V:=by
    have h:=norm_setIntegral_le_of_norm_le_const
      (μ:=volume) actualOrdinaryEllBoxFinite432
      (actualOrdinaryEllShiftNorm432 gaugeHs row η C hB z a b)
    change ‖∫ p in physicalMomentumBox,F p‖≤C*(volume physicalMomentumBox).toReal at h
    rw [actualOrdinaryEllBoxVolume432] at h
    exact h
  rw [hShift z a b,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
  rw [mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_real,abs_of_nonneg (by positivity:0≤(1/V:ℝ))]
  calc
    _≤(1/V)*(C*V):=mul_le_mul_of_nonneg_left hi (by positivity)
    _=C:=by field_simp [hV.ne'] <;> ring

/-- Exact original hEll analytic receipt from actual shifted
Fourier contour proof and actual bounded positive root. -/
theorem actualOrdinaryEllAbsFromShift432
    (gaugeHs:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (η C:ℝ)(hη:0<η)(hC:0≤C)
    (hShift:ActualOrdinaryEllShiftIdentity432 gaugeHs row η)
    (hB:ActualOrdinaryEllShiftEntryBound432 gaugeHs row η C):
    ActualOrdinaryEllCoverAbsSummable432 gaugeHs row:=
  actualOrdinaryEllCoverAbsFromDecay432 gaugeHs row η C hη hC
    (actualOrdinaryEllDecayFromShift432 gaugeHs row η C hC hShift hB)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllDecayFromShift432
#print axioms Step17Source.Occupied.Marked.actualOrdinaryEllAbsFromShift432
