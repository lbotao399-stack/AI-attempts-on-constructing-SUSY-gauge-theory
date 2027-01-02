import ActualFirstHeldDeterminantPhysicalBank432
import ActualOwnerWindowDiagonalBand432
import ActualOwnerComplexHaarDeficit432
import Step05ActualFirstTypedOwnerAncillaryAssembly432
import ActualOldOwnerAncillaryAbsorb432

/-! Native source candidate: original physical determinant, frozen
chart normalizer and exact actual first owner counts/one delay.
Actual selected and flat Gram band is the fixed-L local gauge
chart coercivity receipt, not a physical spectral gap. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ){Seed H Z:Type}[Fintype Seed][Fintype H]

theorem actualFirstHeldLocalPairPressure432
    (D:ActualFirstHeldDeterminantInputs432 N M (Seed:=Seed)(H:=H)(Z:=Z))
    (z:Z)(e:FineLink N)(m0 M0:ℝ)(hm:0<m0)(hM:m0≤M0)
    (hA:(actualFirstHeldSelectedDetGram432 N M L D z).PosDef)
    (hF:(actualFirstHeldReferenceDetGram432 N M L D).PosDef)
    (hl:(actualFirstHeldSelectedDetGram432 N M L D z-m0•(1:Matrix (FineCol N) (FineCol N) ℝ)).PosSemidef)
    (hu:(M0•(1:Matrix (FineCol N) (FineCol N) ℝ)-actualFirstHeldSelectedDetGram432 N M L D z).PosSemidef)
    (hlF:(actualFirstHeldReferenceDetGram432 N M L D-m0•(1:Matrix (FineCol N) (FineCol N) ℝ)).PosSemidef)
    (huF:(M0•(1:Matrix (FineCol N) (FineCol N) ℝ)-actualFirstHeldReferenceDetGram432 N M L D).PosSemidef):
    ((-actualFirstHeldDeterminantValue432 N M L D z (.localPair e):ℝ):ℂ).re≤3*M0/(2*m0) :=
  actualOwnerPhysicalPairedLogFromSpectral432
    (actualFirstHeldSelectedDetGram432 N M L D z)
    (actualFirstHeldReferenceDetGram432 N M L D)
    (compoundFullWindowRoster N D.radius) (compoundFullWindowRoster N D.radius)
    e m0 M0 hm hM hA hF hl hu hlF huF

def actualFirstOwnerFinePoly432 (L:ℕ)(B0:ℝ):ℝ:=
  4*(2*B0+1)^4*((2*(L:ℝ))^4*4)

def actualFirstOwnerTagPoly432 (B0:ℝ):ℝ:=
  4*(2*B0+1)^4*6

theorem actualFirstOwnerCountPolynomial432 (b:ℕ)(x B0:ℝ)(hx:1≤x)
    (hB:0≤B0)(hb:(b:ℝ)≤B0*x^2):
    (actualFirstOwnerFineCountCost432 L b:ℝ)≤actualFirstOwnerFinePoly432 L B0*x^8 ∧
    (actualFirstOwnerTagCountCost432 b:ℝ)≤actualFirstOwnerTagPoly432 B0*x^8:=by
  have hball:(2*(b:ℝ)+1)^4≤(2*B0+1)^4*x^8:=by
    have h:(2*(b:ℝ)+1)≤(2*B0+1)*x^2:=by nlinarith
    calc
      _≤((2*B0+1)*x^2)^4:=pow_le_pow_left₀ (by positivity) h _
      _=_:=by ring
  constructor
  · unfold actualFirstOwnerFineCountCost432 actualFirstOwnerFinePoly432
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hball (show 0≤4*((2*(L:ℝ))^4*4) by positivity)]
  · unfold actualFirstOwnerTagCountCost432 actualFirstOwnerTagPoly432
    push_cast
    nlinarith

/-- Literal first counts, not ordinary L^4/5-tag roster. -/
theorem actualFirstOwnerCountAbsorb432
    (b:ℕ)(x B0 G P H0 g0 g t S βre c cS:ℝ)
    (hx:1≤x)(hB:0≤B0)(hb:(b:ℝ)≤B0*x^2)
    (hG:0≤G)(hP:0≤P)(hH:0≤H0)(hg0:0≤g0)(hGcap:G≤g0*x)
    (hg:0<g)(ht:t=g*S)(hβ:(1/2:ℝ)≤βre*g^2)(hc:0<c)(hcS:0<cS)
    (hlog:20≤Real.log x)
    (hSize:4*(g0*actualFirstOwnerFinePoly432 L B0+
        P*actualFirstOwnerFinePoly432 L B0+H0*actualFirstOwnerTagPoly432 B0)/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤S):
    G*(actualFirstOwnerFineCountCost432 L b:ℝ)+
      P*(actualFirstOwnerFineCountCost432 L b:ℝ)+
      H0*(actualFirstOwnerTagCountCost432 b:ℝ)≤βre*c*t^2/2 := by
  let f0:=actualFirstOwnerFinePoly432 L B0
  let t0:=actualFirstOwnerTagPoly432 B0
  let A:=g0*f0+P*f0+H0*t0
  have hCount:=actualFirstOwnerCountPolynomial432 L b x B0 hx hB hb
  have hPow:=actualOldOwnerAncillaryPolynomial432 x G P H0 _ _ _ g0 f0 f0 t0
    hx hG hP hH hg0 (by dsimp [f0,actualFirstOwnerFinePoly432];positivity)
    (by dsimp [f0,actualFirstOwnerFinePoly432];positivity) (by dsimp [t0,actualFirstOwnerTagPoly432];positivity)
    hGcap hCount.1 hCount.1 hCount.2 (by positivity) (by positivity) (by positivity)
  have hDelay:=actualOldOwnerActualScaleAbsorb432 x S c cS A hx hc hcS
    (by dsimp [A,f0,t0,actualFirstOwnerFinePoly432,actualFirstOwnerTagPoly432];positivity)
    hlog hSize hS
  exact actualOldOwnerAncillaryBetaAbsorb432 g t S βre c _ hg hc ht hβ (hPow.trans hDelay)

/-- Exact normalization on the original admitted complex beta trial.
The additive constant is spent once per frozen physical link. -/
theorem actualFirstHeldComplexFrozenPressure432 (j0 g:ℝ)
    (hj:0<j0)(hg:0<g)(hg1:g≤1)(ζ:ℂ)
    (hζ:ζ≠0)(hcap:‖ζ‖≤3/g^2):
    ‖(actualOwnerComplexChartSg432 j0 ζ)⁻¹‖≤
      Real.exp (actualOldOwnerChartG432 j0 g+(3/2:ℝ)*Real.log 3) :=
  actualOwnerComplexChartSgBound432 j0 g hj hg hg1 ζ hζ hcap

end Step17Source.Occupied.HardTwo
