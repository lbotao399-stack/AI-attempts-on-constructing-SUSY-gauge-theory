import Step05ActualFirstCorrectedOutputGraphBorel432
import ActualStationaryGraphHav432
import ActualFirstMeasuredStationaryFromProtectedTable432

/-! Actual measured stationary graph Gout Borel as fixed true
tensor evaluated on repaired Wstar. Signed H/translation, full
SU2 Haar color projection, spin reality and one final AP restoration
preserve original labels. No new sampled gauge field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N:ℕ+}{Read:Type}
local notation "HB" => ActualFirstHeldCountableColorPath432
local notation "S" => SpinSite N
open ActualFirstHeldCountableColorPath432
variable (U:Z→Paper.GaugeField N)(hU:∀e,Measurable (fun z=>U z e))(z0:Z)

theorem actualFirstStationaryBasedValueBorel432 (x:Paper.Lattice N)
    (c:ActualStationaryBasedCurvature)(a:Fin 3):
    Measurable (fun z=>actualStationaryBasedValue (U z) x c a):=by
  have hT:=actualFirstPaperTransportBorel432 U hU x (actualStationaryBasedRoute N.val c)
  have hV:=continuous_subtype_val.measurable.comp hT
  unfold actualStationaryBasedValue actualStationaryPaperCurvature
  exact measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul
    (Complex.measurable_re.comp (continuous_trace.measurable.comp (measurable_const.mul hV)))))

theorem actualFirstStationaryHPullLinkBorel432 (h:ActualStationaryHChannel)(t:Paper.Lattice N)
    (e:ActualStationaryLink N):
    Measurable (fun z=>actualStationaryHPullField h t (U z) e):=by
  unfold actualStationaryHPullField
  by_cases h0:h.2 e.2
  · simpa [h0] using hU (actualStationaryHPositiveRead h t e)
  · simpa [h0] using (hU (actualStationaryHPositiveRead h t e)).inv

variable {k:ℕ}(inc:ActualStationaryAxisIncidence N)(Key:S→S→Type)
variable (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
variable (B:ActualStationaryGraphTensor N k)
variable (readMap:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)

theorem actualFirstStationaryPeriodicDegreeCoeffBorel432 (i j:S)(p:Key i j)(b c:Fin 3):
    Measurable (fun z=>actualStationaryPeriodicDegreeCoeff inc (U z) B (decode i j p) b c):=by
  unfold actualStationaryPeriodicDegreeCoeff
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.measurable_sum
  intro d _
  apply Measurable.mul
  · apply Finset.measurable_sum
    intro colors _
    exact (Finset.measurable_prod _ (fun q _=>actualFirstStationaryBasedValueBorel432 U hU i.1
      (actualStationarySelectedHit inc (decode i j p) q) (colors q))).mul measurable_const
  · exact actualFirstPaperTransportAdjointBorel432 U hU i.1 (decode i j p).endpoint d c

def actualFirstHeldStationaryPeriodicDegree432:HB Z S S Read:=
  ⟨actualStationaryPeriodicDegreeBank inc Key decode (U z0) B readMap stride a,
    fun z=>(actualStationaryPeriodicDegreeBank inc Key decode (U z) B readMap stride a).coeff⟩

theorem actualFirstHeldStationaryPeriodicDegreeBorel432:
    (actualFirstHeldStationaryPeriodicDegree432 U z0 inc Key decode B readMap stride a).borel:=by
  intro i j p b c
  exact actualFirstStationaryPeriodicDegreeCoeffBorel432 U hU inc Key decode B i j p b c

theorem actualFirstHeldStationaryPeriodicDegreeAt432(z:Z):
    (actualFirstHeldStationaryPeriodicDegree432 U z0 inc Key decode B readMap stride a).at z=
      actualStationaryPeriodicDegreeBank inc Key decode (U z) B readMap stride a:=rfl

def actualFirstHeldStationaryRealityImage432 (A:HB Z S S Read):HB Z S S Read where
  shape:=actualStationarySpinRealityImage A.shape
  coeff z i j p:=(actualStationarySpinRealityImage (A.at z)).coeff i j p

theorem actualFirstHeldStationaryRealityImageBorel432 (A:HB Z S S Read)(hA:A.borel):
    (actualFirstHeldStationaryRealityImage432 A).borel:=by
  intro i j p b c
  exact measurable_const.mul (continuous_star.measurable.comp
    (hA (i.1,p.1) (j.1,p.2.1) p.2.2 b c))

def actualFirstHeldStationarySpatialPush432 (h:ActualStationaryHChannel)
    (t:Paper.Lattice N)(A:HB Z S S Read):HB Z S S Read where
  shape:=actualStationarySpinSpatialPush h t A.shape
  coeff z i j p:=(actualStationarySpinSpatialPush h t (A.at z)).coeff i j p

theorem actualFirstHeldStationarySpatialPushBorel432 (h:ActualStationaryHChannel)
    (t:Paper.Lattice N)(A:HB Z S S Read)(hA:A.borel):
    (actualFirstHeldStationarySpatialPush432 h t A).borel:=by
  intro i j p b c
  exact measurable_const.mul (hA (actualStationaryHSpatialInv h t i.1,p.1)
    (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2 b c)

def actualFirstHeldStationaryChannelPush432 (h:ActualStationaryHChannel)(t:Paper.Lattice N)
    (A:HB Z S S Read):HB Z S S Read:=
  let B:=scale (1/2:ℂ) (add A (actualFirstHeldStationaryRealityImage432 A))
  actualFirstHeldStationarySpatialPush432 h t
    (if actualStationaryHImproper h then scale (-1) (adj B) else B)

theorem actualFirstHeldStationaryChannelPushBorel432(h:ActualStationaryHChannel)(t:Paper.Lattice N)
    (A:HB Z S S Read)(hA:A.borel):
    (actualFirstHeldStationaryChannelPush432 h t A).borel:=by
  unfold actualFirstHeldStationaryChannelPush432
  apply actualFirstHeldStationarySpatialPushBorel432
  have hb:=scale_borel (1/2:ℂ) _ (add_borel _ _ hA (actualFirstHeldStationaryRealityImageBorel432 A hA))
  split
  · exact scale_borel _ _ (adj_borel _ hb)
  · exact hb

theorem actualFirstHeldStationaryChannelPushAt432(h:ActualStationaryHChannel)(t:Paper.Lattice N)
    (A:HB Z S S Read)(z:Z):
    (actualFirstHeldStationaryChannelPush432 h t A).at z=actualStationaryGraphChannelPush h t (A.at z):=by
  unfold actualFirstHeldStationaryChannelPush432 actualStationaryGraphChannelPush actualStationarySpinRealityAverage
  split <;> rfl

variable (cut:Paper.Lattice N)

/-- Original full deterministic H/translation sum, same actual
color-average tensor evaluated once, AP restored after push. -/
def actualFirstHeldStationaryAveragedDegree432:HB Z S S Read:=
  ⟨actualStationaryAveragedDegreeBank inc Key decode (U z0) cut B readMap stride a,
    fun z=>(actualStationaryAveragedDegreeBank inc Key decode (U z) cut B readMap stride a).coeff⟩

theorem actualFirstHeldStationaryAveragedDegreeAt432(z:Z):
    (actualFirstHeldStationaryAveragedDegree432 U z0 inc Key decode B readMap stride a cut).at z=
      actualStationaryAveragedDegreeBank inc Key decode (U z) cut B readMap stride a:=rfl

theorem actualFirstHeldStationaryAveragedDegreeBorel432:
    (actualFirstHeldStationaryAveragedDegree432 U z0 inc Key decode B readMap stride a cut).borel:=by
  intro i j p b c
  let t:=p.1
  let h:=p.2.1
  let P:=actualFirstHeldStationaryPeriodicDegree432 (fun z=>actualStationaryHPullField h t (U z)) z0
    inc Key decode (actualStationaryGraphColorAverage B) (readMap∘actualStationaryHPositiveRead h t) stride a
  have hP:=actualFirstHeldStationaryPeriodicDegreeBorel432 _ (actualFirstStationaryHPullLinkBorel432 U hU h t)
    z0 inc Key decode (actualStationaryGraphColorAverage B) (readMap∘actualStationaryHPositiveRead h t) stride a
  have hPush:=actualFirstHeldStationaryChannelPushBorel432 h t P hP i j p.2.2 b c
  have he:∀z,(actualFirstHeldStationaryAveragedDegree432 U z0 inc Key decode B readMap stride a cut).coeff z i j p b c=
      actualOccupiedPaperAP cut i.1
        (canonicalRoute (fun μ=>(actualFirstHeldStationaryChannelPush432 h t P).shape.lift i j p.2.2 μ/(stride:ℤ)))*
      ((1/((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ)))*
       (actualFirstHeldStationaryChannelPush432 h t P).coeff z i j p.2.2 b c):=by
    intro z
    simp [actualFirstHeldStationaryAveragedDegree432,actualStationaryAveragedDegreeBank,
      actualStationaryRestoreAP,t,h,P,actualFirstHeldStationaryChannelPushAt432,
      actualFirstHeldStationaryPeriodicDegreeAt432,Matrix.smul_apply,smul_eq_mul]
  simp_rw [he]
  exact measurable_const.mul (measurable_const.mul hPush)

section ActualFirstMeasured
variable {M:ℕ+}{I:Type*}[Fintype I][Nonempty I][DecidableEq I]
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)(m:ℕ)
variable (cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)(Ucopy:Paper.GaugeField (N*2))
variable (T:ActualFirstProtectedReferenceTable432 N M (I:=I) step hNM cutN (cutN+1) Ucopy)
variable (tree:ActualStationaryPaperTree (N*2))(η K a0:ℝ)
variable (readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
variable (incM:ActualStationaryAxisIncidence M)(Wstar:Z→Paper.GaugeField M)
local notation "J0" => actualFirstTableUncutStationaryHardJet432 step hNM cutN cutOut Ucopy T tree
local notation "Y1" => actualFirstMeasuredY1FromHardJet432 step.L m step.hL J0 cutN cutOut η K a0 readX readC
local notation "Y2" => actualFirstMeasuredResidual2FromHardJet432 step.L m step.hL J0 cutN cutOut
  η K a0 readX readC incM
local notation "cc" => actualCenteredCoarseCut M cutOut
local notation "ro" => readC∘actualCenteredCoarseRead M cutOut
local notation "U0" => fun z=>actualCenteredCoarseField M cutOut (Wstar z)

def actualFirstHeldMeasuredGoutFromTable432 (p0:Z):HB Z (SpinSite M) (SpinSite M) Read:=
  add (actualFirstHeldStationaryAveragedDegree432 U0 p0 incM (ActualFirstStationaryLiftKey432 1 incM)
      (actualFirstStationaryLiftDecode432 incM) Y1 ro step.L a0 cc)
    (actualFirstHeldStationaryAveragedDegree432 U0 p0 incM (ActualFirstStationaryLiftKey432 2 incM)
      (actualFirstStationaryLiftDecode432 incM) Y2 ro step.L a0 cc)

theorem actualFirstHeldMeasuredGoutFromTableAt432 (p0 p:Z):
    (actualFirstHeldMeasuredGoutFromTable432 step hNM m cutN cutOut Ucopy T tree η K a0
      readX readC incM Wstar p0).at p=
      actualFirstMeasuredGoutFromProtectedTable432 step hNM m cutN cutOut Ucopy T tree
        η K a0 readX readC incM (Wstar p):=by
  simp only [actualFirstHeldMeasuredGoutFromTable432,add_at,actualFirstHeldStationaryAveragedDegreeAt432,
    actualFirstMeasuredGoutFromProtectedTable432,actualFirstMeasuredGoutFromHardJet432,
    actualFirstMeasuredG1FromHardJet432]

theorem actualFirstHeldMeasuredGoutFromTableBorel432 (p0:Z)
    (hWstar:∀e,Measurable (fun z=>Wstar z e)):
    (actualFirstHeldMeasuredGoutFromTable432 step hNM m cutN cutOut Ucopy T tree η K a0
      readX readC incM Wstar p0).borel:=by
  have hU:∀e,Measurable (fun z=>U0 z e):=fun e=>hWstar _
  exact add_borel _ _
    (actualFirstHeldStationaryAveragedDegreeBorel432 U0 hU p0 incM _ _ Y1 ro step.L a0 cc)
    (actualFirstHeldStationaryAveragedDegreeBorel432 U0 hU p0 incM _ _ Y2 ro step.L a0 cc)

end ActualFirstMeasured

end
end Step17Source.Occupied.Marked
