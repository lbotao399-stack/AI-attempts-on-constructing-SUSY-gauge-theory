import FreeActualOpenAmplitude
import FreeZeroPointGramLite
import FreeSmoothWeylRows

/-! ModelsFree requires null of the actual POINT kernel, rather than
null for one chosen compact smearing. One separated reflected pair
at times −1,+1 detects every free polynomial wave directly with a
strict positive heat factor. No auxiliary smeared Fourier factor. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ComplexConjugate
open LatticeGap LatticeDag.FieldNodes
namespace LinearJets.RadialGaussian

def singletonWord(V:Label):Wd:=[(V,0)]

def bareLabelAmp(V:Label)(s t:ℕ)(p:Sector s t):ℂ:=
  pointLabelAmp (fun _:Fin 1=>0) (fun _=>V)s t p

def dampedLabelAmp(V:Label)(s t:ℕ)(p:Sector s t):ℂ:=
  pointLabelAmp (fun _:Fin 1=>e0) (fun _=>V)s t p

def particleEnergy(s t:ℕ)(p:Sector s t):ℝ:=
  (∑ i:Fin s,energy(p.1 i).1)+(∑ j:Fin t,energy(p.2 j).1)

def positiveMomentum(s t:ℕ):Set(Sector s t):=
  {p | (∀ i:Fin s,(p.1 i).1≠0) ∧ (∀ j:Fin t,(p.2 j).1≠0)}

theorem momentum_open(s t:ℕ):IsOpen(positiveMomentum s t):=by
  unfold positiveMomentum
  rw[show {p:Sector s t|(∀ i:Fin s,(p.1 i).1≠0) ∧
      (∀ j:Fin t,(p.2 j).1≠0)}=
    (⋂ i:Fin s,{p:Sector s t|(p.1 i).1≠0})∩
      (⋂ j:Fin t,{p:Sector s t|(p.2 j).1≠0}) by ext p; simp]
  exact (isOpen_iInter_of_finite fun i=>
    isOpen_ne (continuous_fst.comp((continuous_apply i).comp continuous_fst)) continuous_const).inter
    (isOpen_iInter_of_finite fun j=>
    isOpen_ne (continuous_fst.comp((continuous_apply j).comp continuous_snd)) continuous_const)

instance shellMeasure_openPos: shellMeasure.IsOpenPosMeasure:=by
  unfold shellMeasure
  exact Measure.isOpenPosMeasure_smul (by positivity)

instance evenMode_openPos:evenModeMeasure.IsOpenPosMeasure:=by
  unfold evenModeMeasure
  infer_instance

instance oddMode_openPos:oddModeMeasure.IsOpenPosMeasure:=by
  unfold oddModeMeasure
  infer_instance

instance sectorMeasure_openPos(s t:ℕ):(sectorMeasure s t).IsOpenPosMeasure:=by
  unfold sectorMeasure
  infer_instance

def pairPoints:Fin 2→E4:=![ -e0,e0]
def pairLabels(V:Label):Fin 2→Label:=![starLabel V,V]

theorem pairPoints_inj:Function.Injective pairPoints:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  · have e:=congrArg(fun x:E4=>x 0)h
    simp[pairPoints,e0,EuclideanSpace.single] at e
  · have e:=congrArg(fun x:E4=>x 0)h
    simp[pairPoints,e0,EuclideanSpace.single] at e

/-- Actual finite single-slot point Gram. Values of V are the
literal label polynomial; no independent hypothetical amplitudes.
All remaining premises are analytic registration of the exact source
proved in the finite matching argument and physical Weyl chart. -/
structure ActualPointGramSource:Prop where
  gram : ∀ V,
    (GLabels 2 pairPoints(pairLabels V)).re=
      ∑ j:Fin(maxWordFactors(singletonWord V)+1)×Fin(maxWordFactors(singletonWord V)+1),
        sectorWeight j.1.val j.2.val*
          ∫ p:Sector j.1.val j.2.val,‖dampedLabelAmp V j.1.val j.2.val p‖^2
            ∂sectorMeasure j.1.val j.2.val
  continuous : ∀ V s t,ContinuousOn(dampedLabelAmp V s t)(positiveMomentum s t)
  integral : ∀ V s t,Integrable(fun p=>‖dampedLabelAmp V s t p‖^2)(sectorMeasure s t)
  heat : ∀ V s t p,p∈positiveMomentum s t→
    dampedLabelAmp V s t p=(Real.exp(-particleEnergy s t p):ℂ)*bareLabelAmp V s t p
  chart : ∀ V,
    (∀ s t,s≤maxWordFactors(singletonWord V)→t≤maxWordFactors(singletonWord V)→
      EqOn(bareLabelAmp V s t)0(positiveMomentum s t))→
      RadialWick.fullSymbol(rawRepresentative V)=0

theorem actual_point_null (h:ActualPointGramSource)
    (R:RadialRaw.RadialEvaluation)(K:RadialRaw.OrdinaryFreeKernel):null GLabels≤freeNull:=by
  intro V hv
  have z:GLabels 2 pairPoints(pairLabels V)=0:=by
    have e:=hv 2 (1:Fin 2)(pairLabels V)pairPoints pairPoints_inj
    simpa[pairLabels,Function.update_eq_self] using e
  let N:=maxWordFactors(singletonWord V)
  let J:=Fin(N+1)×Fin(N+1)
  let X:=fun j:J=>Sector j.1.val j.2.val
  let μ:=fun j:J=>sectorMeasure j.1.val j.2.val
  let U:=fun j:J=>positiveMomentum j.1.val j.2.val
  let A:=fun j:J=>dampedLabelAmp V j.1.val j.2.val
  let w:=fun j:J=>sectorWeight j.1.val j.2.val
  have hz:∑ j:J,w j*(∫ p,‖A j p‖^2 ∂μ j)=0:=by
    have e:=h.gram V
    rw[z] at e
    exact e.symm
  letI : ∀ j,(μ j).IsOpenPosMeasure:=fun j=>sectorMeasure_openPos _ _
  have hz':∀ j:J,EqOn(A j)0(U j):=
    FreeZeroPointGramLite.sector_integral_open μ U (fun j=>momentum_open _ _) A
      (fun j=>h.continuous _ _ _) w (fun j=>by dsimp[w,sectorWeight];positivity)
      (fun j=>h.integral _ _ _) hz
  have hFull:=h.chart V(fun s t hs ht=>
    FreeZeroPointGramLite.remove_heat(positiveMomentum s t)
      (dampedLabelAmp V s t)(bareLabelAmp V s t)(fun p=>-particleEnergy s t p)
      (h.heat V s t)(hz' (⟨s,Nat.lt_succ_of_le hs⟩,⟨t,Nat.lt_succ_of_le ht⟩)))
  have he:RadialRaw.fullLabel R V=0:=by
    rw[RadialRaw.fullLabel_mk R V(rawRepresentative V)(rawRepresentative_mk V).symm]
    exact hFull
  rw[←RadialRaw.ker_fullLabel R K]
  exact he

#print axioms LinearJets.RadialGaussian.actual_point_null
end LinearJets.RadialGaussian
