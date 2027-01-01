import ActualHistoryC3LiteralFactor432
import ActualHistoryHermitianSpectralBounds432
import ActualModifiedHistoryMetricRealPositive432

/-! Exact finite quadratic lower from the actual C3 factorization,
with the genuine defect bound. The PSD input is a source-specific
obligation, not assumed in the global construction. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix ComplexOrder MatrixOrder BigOperators

theorem actualHistC3RangeLower432
    (F:HistMomentum→Matrix HistTwo HistTwo ℂ)
    (p:HistMomentum)(hp:∀i,(p i).im=0)(m:ℝ)
    (hFact:histDnextStar 2 p*actualC3FromDefect F 0 p*histDnext 2 p=F p)
    (hLower:(F p-(m:ℂ) • (histDnextStar 2 p*histDnext 2 p)).PosSemidef)
    (u:HistTwo→ℂ):
    0≤star (histDnext 2 p *ᵥ u) ⬝ᵥ
        ((actualC3FromDefect F 0 p-(m:ℂ) • (1:Matrix HistThree HistThree ℂ)) *ᵥ
          (histDnext 2 p *ᵥ u)):=by
  let E:=histDnext 2 p
  let B:=actualC3FromDefect F 0 p
  have hstar:histDnextStar 2 p=Eᴴ:=actualHistDnextRealStar432 2 p hp
  rw [hstar] at hFact hLower
  change Eᴴ*B*E=F p at hFact
  change (F p-(m:ℂ) • (Eᴴ*E)).PosSemidef at hLower
  have hc:Eᴴ*(B-(m:ℂ) • (1:Matrix HistThree HistThree ℂ))*E=
    F p-(m:ℂ) • (Eᴴ*E):=by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hFact]
  have hz:=hLower.dotProduct_mulVec_nonneg u
  rw [←hc] at hz
  change 0≤star (E *ᵥ u) ⬝ᵥ ((B-(m:ℂ) • (1:Matrix HistThree HistThree ℂ)) *ᵥ (E *ᵥ u))
  simpa only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul] using hz
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistC3RangeLower432
