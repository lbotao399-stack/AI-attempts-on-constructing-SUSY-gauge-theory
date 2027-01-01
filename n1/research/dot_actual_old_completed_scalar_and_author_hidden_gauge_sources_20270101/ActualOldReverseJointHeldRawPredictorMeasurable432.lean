import ActualOldReverseHeldRawPredictorMeasurable432

/-! Joint frozen-Haar/used reverse parameter source. Same
actual held numerical field formula, with fixed genuine
selected geometry/window/frozen mask and variable copied
rows, held/frozen fields and previous completion values.
No topology on dynamic choices: use their actual finite
partition as separate fixed charts. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualOldReverseRawTaggedPredictor432
open MeasureTheory
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (w:Windows I (Link n×Fin 3))(A:Z→Rows (Link n×Fin 3) R)
variable (hL:∀r i,Measurable (fun z=>(A z).L r i))
variable (hf:∀r,Measurable (fun z=>(A z).f r))
variable (g:ℝ)(Ubar UF:Z→Config n)(frozen:Link n→Bool)
variable (hB:∀e i j,Measurable (fun z=>fundamental (Ubar z e) i j))
variable (hF:∀e i j,Measurable (fun z=>fundamental (UF z e) i j))
variable (S:Finset I)(v:Z→(S→ℝ))(unused:Z→I→ℝ)
variable (hv:∀i,Measurable (fun z=>v z i))
variable (hu:∀i,Measurable (fun z=>unused z i))

theorem actualOldJointHeldCompletionMeasurable432(i:I):
    Measurable (fun z=>actualHeldCompletion S (v z) (unused z) i):=by
  classical
  by_cases hi:i∈S
  · simpa [actualHeldCompletion,hi] using hv ⟨i,hi⟩
  · simpa [actualHeldCompletion,hi] using hu i

def actualOldJointHeldRawNative432(z:Z):Config n:=
  actualHeldNativeField w (A z) g (Ubar z) (UF z) frozen
    (actualHeldCompletion S (v z) (unused z))

include hL hf hB hF hv hu in
theorem actualOldJointHeldRawNativeMeasurable432:
    Measurable (actualOldJointHeldRawNative432 w A g Ubar UF frozen S v unused):=by
  apply measurable_pi_lambda _;intro e
  apply actualNativeSU2FromEntriesMeasurable432
  intro i j
  unfold actualOldJointHeldRawNative432
  exact actualHeldFundamentalEntry_measurable432 w A hL hf
    (fun z=>actualHeldCompletion S (v z) (unused z))
    (actualOldJointHeldCompletionMeasurable432 S v unused hv hu)
      g Ubar UF frozen e i j hB hF

variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)
variable (a:Site m→TagA)(b:Link m→TagB)(hδ:G.δQ≤1)
variable (hUnique:∀(y:Site m)(U:Config n),rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y)

include hL hf hB hF hv hu hUnique in
theorem actualOldJointHeldTaggedRawQMeasurable432:
    Measurable (fun z=>rawPredictor432 G
      (actualOldJointHeldRawNative432 w A g Ubar UF frozen S v unused z) a b hδ):=
  (rawPredictorMeasurable432 G hUnique a b hδ).comp
    (actualOldJointHeldRawNativeMeasurable432 w A hL hf g Ubar UF frozen hB hF S v unused hv hu)

include hL hf hB hF hv hu hUnique in
theorem actualOldJointHeldTaggedRawLikelihoodMeasurable432
    (l:ActualOldReverseLikelihoodKey432 m):
    Measurable (fun z=>rawReverseLikelihood432 G
      (actualOldJointHeldRawNative432 w A g Ubar UF frozen S v unused z) a b l):=
  (rawReverseLikelihoodMeasurable432 G hUnique a b l).comp
    (actualOldJointHeldRawNativeMeasurable432 w A hL hf g Ubar UF frozen hB hF S v unused hv hu)

include hL hf hB hF hv hu hUnique in
theorem actualOldJointHeldTaggedRawLikelihoodProductMeasurable432
    (P:Finset (ActualOldReverseLikelihoodKey432 m)):
    Measurable (fun z=>∏l∈P,(rawReverseLikelihood432 G
      (actualOldJointHeldRawNative432 w A g Ubar UF frozen S v unused z) a b l:ℂ)):=by
  apply Finset.measurable_prod;intro l _
  exact Complex.measurable_ofReal.comp
    (actualOldJointHeldTaggedRawLikelihoodMeasurable432 w A hL hf g Ubar UF frozen hB hF S v unused hv hu G a b hUnique l)

end
end Step17Source.Occupied.Marked
