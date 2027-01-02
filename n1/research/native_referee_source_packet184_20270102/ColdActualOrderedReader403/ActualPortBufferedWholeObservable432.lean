import ActualPortBufferedDiagonalPhysicalCore432
import ActualPortAuxWholeContactSupport432
import ActualPortTargetWholeAdditiveContact432
import ActualPortBufferedPastBandGeometry432
/-! One canonical whole auxiliary observable of the actual
transported Buffered mark. Exact diagonal terminal mark on the
physical raw links, original charge and AP coordinates, literal
centered mass scaling and fixed full auxiliary contact. Its
actual past/Tame/local proof uses the original band support.
No claim the physical-to-auxiliary fitted marked discrepancy
is small or that this one law closes WordComparison. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Pastry YM.CF.Tulip YM.CF.Rush YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire YM.CF.Reed YM.CF.Skye YM.CF.Scree YM.CF.Buffered YM.RG MeasureTheory Matrix Finset
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1100000
local instance : MeasurableSpace TargetMatrixSU2:=borel _
local instance : BorelSpace TargetMatrixSU2:=⟨rfl⟩
variable {m B:Side}
local notation "N"=>CSide m B
variable [LinearOrder (Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
variable [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]
local notation "n"=>Tx N (Fin 3)
local instance : DecidableEq (Tx (CSide m B) (Fin 3)):=LinearOrder.toDecidableEq
def actualPortBufferedWholeContactLinear432(a:ℂ):
    actualPortGrass432 n→ₗ[ℂ]actualPortGrass432 n:=
  let S:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 n:=
    ExteriorAlgebra.map (a • (1:Op n)).toLin'
  S.toLinearMap.comp ((actualPortAuxWholeContactLinear432 (-spin N (Fin 3) actualPortTargetChargeLight432)).comp S.toLinearMap)
def actualPortBufferedWholeObservable432(X:Sheen m B)(d:Site N)(μ:ℝ)(f:Mark N)
    (U:TargetNativeGaugeField (N*2)):actualPortGrass432 n:=
  actualPortBufferedWholeContactLinear432 (Real.sqrt (1+μ):ℝ)
    (actualPortBufferedDiagonalPhysicalMark432 X d f U)
theorem actualPortBufferedWholeObservableTame432(X:Sheen m B)(d:Site N)(μ:ℝ)(f:Mark N)
    {S:Support (More N)}{b:Bool}(hf:AtSupport b S f)
    (r:actualPortGrass432 n→ₗ[ℂ]ℂ):
    Measurable (fun U=>r (actualPortBufferedWholeObservable432 X d μ f U)) ∧
      ∃C:ℝ,∀U,‖r (actualPortBufferedWholeObservable432 X d μ f U)‖≤C:=
  actualPortBufferedDiagonalPhysicalMarkTame432 X d f hf
    (r.comp (actualPortBufferedWholeContactLinear432 (Real.sqrt (1+μ):ℝ)))

theorem actualPortBufferedWholeObservablePast432(X:Sheen m B)(d:Site N)(μ:ℝ)(f:Mark N)
    {w:ℕ}{b:Bool}(hw:2≤w)(hf:AtSupport b (band N 3 ((CSide m B).val:ℤ) w) f)
    (U:TargetNativeGaugeField (N*2)):
    actualPortBufferedWholeObservable432 X d μ f U∈actualPortTargetPastGrass432 N:=by
  let O:=actualPortBufferedDiagonalPhysicalMark432 X d f U
  let a:ℂ:=(Real.sqrt (1+μ):ℝ)
  have hp:O∈actualPortTargetPastGrass432 N:=
    actualPortBufferedDiagonalPhysicalMarkPast432 X d f hf
      (fun i hi=>actualPortBufferedPastBandMode432 hw i hi) U
  unfold actualPortBufferedWholeObservable432 actualPortBufferedWholeContactLinear432
  change ExteriorAlgebra.map (a • (1:Op n)).toLin'
    (actualPortAuxWholeContactPoly432 (-spin N (Fin 3) actualPortTargetChargeLight432)
      (ExteriorAlgebra.map (a • (1:Op n)).toLin' O))∈actualPortTargetPastGrass432 N
  exact actualPortPhysicalScalarPast432 _ _
    (actualPortAuxWholeContactPast432 _ _ (actualPortPhysicalScalarPast432 _ _ hp))
theorem actualPortBufferedWholeObservableLinks432(X:Sheen m B)(d:Site N)(μ:ℝ)(f:Mark N)
    {w:ℕ}{b:Bool}(hw:2≤w)(hf:AtSupport b (band N 3 ((CSide m B).val:ℤ) w) f)
    (U V:TargetNativeGaugeField (N*2))
    (h:∀e,@actualPortTargetPastLink432 (CSide m B) e→U e=V e):
    actualPortBufferedWholeObservable432 X d μ f U=actualPortBufferedWholeObservable432 X d μ f V:=by
  let A:Pane N:=(actualPortGaugeMeasurableEquiv432 (N*2)).symm U
  let B':Pane N:=(actualPortGaugeMeasurableEquiv432 (N*2)).symm V
  have hAB:Agrees (band N 3 ((CSide m B).val:ℤ) w) A B':=by
    intro e he he'
    change actualPortSU2MatrixMeasurableEquiv432.symm (U e)=actualPortSU2MatrixMeasurableEquiv432.symm (V e)
    rw [h e (actualPortBufferedPastBandLink432 hw e he)]
  unfold actualPortBufferedWholeObservable432 actualPortBufferedDiagonalPhysicalMark432
  rw [show f (A,A)=f (B',B') from hf.dep _ _ hAB hAB]
end
end Paper
#print axioms Paper.actualPortBufferedWholeObservableTame432
#print axioms Paper.actualPortBufferedWholeObservablePast432
#print axioms Paper.actualPortBufferedWholeObservableLinks432
