import Step05ActualFirstPaperTransportBandBorel432
import Step05ActualFirstContourFourierBorel432

/-! Actual variable-m free compression corrector and direct particle/
hole ends. The actual reference Fourier coefficient at each fixed
ζ and true lift is constant in the held physical coordinate; all
transport reads use raw X and original translated AP cut. Joint ζ
version uses literal parameter Fourier Borel source. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
variable (X:Z→Paper.GaugeField N)(hX:∀e,Measurable (fun z=>X z e))(z0:Z)
variable (L m:ℕ)(hL:0<L)(cut:Paper.Lattice N)
variable (readF:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ)

def actualFirstHeldVariableCorrector432 (ζ:ℂ):HB Z (SpinCompression N M) (SpinCompression N M) Read:=
  ⟨actualFirstVariableCompressionCorrectorBank L m hL ζ (X z0) cut readF a,
    fun z=>(actualFirstVariableCompressionCorrectorBank L m hL ζ (X z) cut readF a).coeff⟩

theorem actualFirstHeldVariableCorrectorAt432 (ζ:ℂ)(z:Z):
    (actualFirstHeldVariableCorrector432 X z0 L m hL cut readF a ζ (M:=M)).at z=
      actualFirstVariableCompressionCorrectorBank L m hL ζ (X z) cut readF a:=rfl

theorem actualFirstHeldVariableCorrectorBorel432 (ζ:ℂ):
    (actualFirstHeldVariableCorrector432 X z0 L m hL cut readF a ζ (M:=M)).borel:=by
  intro i j d b c
  let route:=canonicalRoute (actualSpinCompressionLift L hL i j d)
  by_cases he:actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite L i) route=
      actualSpinCompressionFineSite L j
  · simpa only [actualFirstHeldVariableCorrector432,actualFirstVariableCompressionCorrectorBank,route,
      if_pos he,Matrix.smul_apply,smul_eq_mul] using measurable_const.mul
      (actualFirstPaperTransportAdjointBorel432 X hX (actualSpinCompressionFineSite L i) route b c)
  · simp [actualFirstHeldVariableCorrector432,actualFirstVariableCompressionCorrectorBank,route,he]

def actualFirstHeldVariableFreeParticleEnd432:HB Z (SpinSite M) (SpinSite N) Read:=
  ⟨actualFirstVariableFreeParticleEndBank L m hL (X z0) cut readF a,
    fun z=>(actualFirstVariableFreeParticleEndBank L m hL (X z) cut readF a).coeff⟩

theorem actualFirstHeldVariableFreeParticleEndAt432 (z:Z):
    (actualFirstHeldVariableFreeParticleEnd432 X z0 L m hL cut readF a (M:=M)).at z=
      actualFirstVariableFreeParticleEndBank L m hL (X z) cut readF a:=rfl

theorem actualFirstHeldVariableFreeParticleEndBorel432:
    (actualFirstHeldVariableFreeParticleEnd432 X z0 L m hL cut readF a (M:=M)).borel:=by
  intro i j d b c
  let x:=actualSmoothRoot L i.1
  let route:=canonicalRoute (actualFreeEndLift L hL j d true)
  by_cases he:actualOccupiedPaperRouteEnd x route=j.1
  · simpa only [actualFirstHeldVariableFreeParticleEnd432,actualFirstVariableFreeParticleEndBank,x,route,
      if_pos he,Matrix.smul_apply,smul_eq_mul] using measurable_const.mul
      (actualFirstPaperTransportAdjointBorel432 X hX x route b c)
  · simp [actualFirstHeldVariableFreeParticleEnd432,actualFirstVariableFreeParticleEndBank,x,route,he]

def actualFirstHeldVariableFreeHoleEnd432:HB Z (SpinSite N) (SpinSite M) Read:=
  ⟨actualFirstVariableFreeHoleEndBank L m hL (X z0) cut readF a,
    fun z=>(actualFirstVariableFreeHoleEndBank L m hL (X z) cut readF a).coeff⟩

theorem actualFirstHeldVariableFreeHoleEndAt432 (z:Z):
    (actualFirstHeldVariableFreeHoleEnd432 X z0 L m hL cut readF a (M:=M)).at z=
      actualFirstVariableFreeHoleEndBank L m hL (X z) cut readF a:=rfl

theorem actualFirstHeldVariableFreeHoleEndBorel432:
    (actualFirstHeldVariableFreeHoleEnd432 X z0 L m hL cut readF a (M:=M)).borel:=by
  intro i j d b c
  let route:=canonicalRoute (actualFreeEndLift L hL i d false)
  by_cases he:actualOccupiedPaperRouteEnd i.1 route=actualSmoothRoot L j.1
  · simpa only [actualFirstHeldVariableFreeHoleEnd432,actualFirstVariableFreeHoleEndBank,route,
      if_pos he,Matrix.smul_apply,smul_eq_mul] using measurable_const.mul
      (actualFirstPaperTransportAdjointBorel432 X hX i.1 route b c)
  · simp [actualFirstHeldVariableFreeHoleEnd432,actualFirstVariableFreeHoleEndBank,route,he]

/-- Fixed chart ζ-varying version: same actual reference Fourier
at the current spectral parameter and same original cardinality of
the canonical path. hGram is actual Borel regular symbol source,
not a supplied independent inverse. -/
theorem actualFirstVariableCorrectorJointCoeffBorel432 (ζ:Z→ℂ)(hζ:Measurable ζ)
    (i j:SpinCompression N M)(d:LiftVector)(b c:Fin 3)
    (hGram:∀u v:ActualCellCompression L,Measurable (fun p:Z×(Fin 4→ℝ)=>
      actualFirstVariableCellGram L m hL (fun μ=>(p.2 μ:ℂ)) u v)):
    Measurable (fun z=>(actualFirstVariableCompressionCorrectorBank L m hL (ζ z)
      (X z) cut readF a).coeff i j d b c):=by
  let route:=canonicalRoute (actualSpinCompressionLift L hL i j d)
  by_cases he:actualOccupiedPaperRouteEnd (actualSpinCompressionFineSite L i) route=
      actualSpinCompressionFineSite L j
  · have hR:Measurable (fun z=>actualFreeEndFourier (actualFirstVariableCellResolvent L m hL (ζ z))
          d (actualSpinCompressionCellIndex L hL i) (actualSpinCompressionCellIndex L hL j)):=by
      apply actualFirstParametricFreeEndFourierBorel432
      apply actualFirstMatrixInvBorel432
      intro u v
      exact (hGram u v).sub ((hζ.comp measurable_fst).mul measurable_const)
    simpa only [actualFirstVariableCompressionCorrectorBank,route,if_pos he,Matrix.smul_apply,smul_eq_mul] using
      (hR.mul measurable_const).mul
        (actualFirstPaperTransportAdjointBorel432 X hX (actualSpinCompressionFineSite L i) route b c)
  · simp [actualFirstVariableCompressionCorrectorBank,route,he]

def actualFirstHeldVariableJointCorrector432 (ζ:Z→ℂ):HB Z (SpinCompression N M) (SpinCompression N M) Read:=
  ⟨actualFirstVariableCompressionCorrectorBank L m hL (ζ z0) (X z0) cut readF a,
    fun z=>(actualFirstVariableCompressionCorrectorBank L m hL (ζ z) (X z) cut readF a).coeff⟩

theorem actualFirstHeldVariableJointCorrectorAt432 (ζ:Z→ℂ)(z:Z):
    (actualFirstHeldVariableJointCorrector432 X z0 L m hL cut readF a ζ (M:=M)).at z=
      actualFirstVariableCompressionCorrectorBank L m hL (ζ z) (X z) cut readF a:=rfl

theorem actualFirstHeldVariableJointCorrectorBorel432 (ζ:Z→ℂ)(hζ:Measurable ζ)
    (hGram:∀u v:ActualCellCompression L,Measurable (fun p:Z×(Fin 4→ℝ)=>
      actualFirstVariableCellGram L m hL (fun μ=>(p.2 μ:ℂ)) u v)):
    (actualFirstHeldVariableJointCorrector432 X z0 L m hL cut readF a ζ (M:=M)).borel:=by
  intro i j p b c
  exact actualFirstVariableCorrectorJointCoeffBorel432 X hX L m hL cut readF a ζ hζ i j p b c hGram


end
end Step17Source.Occupied.Marked
