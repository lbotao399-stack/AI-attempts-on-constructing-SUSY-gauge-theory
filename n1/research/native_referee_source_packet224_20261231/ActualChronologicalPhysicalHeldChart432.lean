import ActualOccupiedStableLocalCoefficient432
import ActualFrameExpScalarAndChord432
import ActualLemma11UsedMarginalExtraction432
import ActualSelectedRealCovarianceReceiver432

/-! Original §11.1 held chart, exact physical U=e^(mean+gZ)Ubar and
actual used Gaussian block inverse/y, never independently fitted Q.
A local completion may change unused Z but not the literal selected
coordinate reads; all active masks/windows and row coefficients remain
the full selected data. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualSelectedCovarianceDerived851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {I G R:Type*}[Fintype I][DecidableEq I][DecidableEq G][Fintype R]

/-- Actual normalized Z precision; g=y^-1/2, z is CENTERED at mean.
Even for an empty component this is the same principal covariance
of the actual selected Windows, not a principal precision. -/
def actualHeldLocalPrecision (w:Windows I G)(A:Rows G R)(U:Finset I)(y:ℝ):
    Matrix U U ℝ :=
  y⁻¹ • ((actualUsedCoordinateWindow w U).cov A)⁻¹

theorem actualHeldLocalPrecision_supply
    (w:Windows I G)(A:Rows G R)(U:Finset I)(y:ℝ)(hy:0<y)
    (hC:(w.cov A).PosDef):
    let C:=(actualUsedCoordinateWindow w U).cov A
    let Q:=actualHeldLocalPrecision w A U y
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=by
  intro C Q
  have hCov:C.PosDef:=originalSelectedCovariancePD944 (w.cov A) hC
    ⟨Subtype.val,Subtype.val_injective⟩
  have hPrec:Q.PosDef:=hCov.inv.smul (inv_pos.mpr hy)
  refine ⟨hCov,hPrec,?_⟩
  change (y • (y⁻¹ • C⁻¹))*C=1
  rw [smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hCov.isUnit)

/-- A full active coordinate bank with its actual location embedding.
The special first physical case uses FineCol (stored link,color)
and full compoundWindows; the ordinary source uses its true grid. -/
variable {n:ℕ}[NeZero n]
def actualHeldCoordinate (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z:I→ℝ)(q:Link n×Fin 3):ℝ :=
  if h:∃i,w.loc i=q then
    w.mean A (Classical.choose h)+g*z (Classical.choose h)
  else 0

theorem actualHeldCoordinate_at (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z:I→ℝ)(i:I):
    actualHeldCoordinate w A g z (w.loc i)=w.mean A i+g*z i:=by
  unfold actualHeldCoordinate
  have h:∃j,w.loc j=w.loc i:=⟨i,rfl⟩
  rw [dif_pos h]
  have e:Classical.choose h=i:=w.loc.injective (Classical.choose_spec h)
  rw [e]

/-- Exact original selected physical reconstruction. Frozen positions
are literal held group arguments, tree coordinates fixed by copied Ubar.
The group exponential is the entire real SU2 source already proved.
No chart protector is inferred just from this globally defined value. -/
def actualHeldNativeField (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z:I→ℝ):Config n :=
  fun e=>if frozen e then UF e else
    actualFrameExpGroup (fun c=>actualHeldCoordinate w A g z (e,c))*Ubar e

theorem actualHeldNativeField_frozen (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z:I→ℝ)(e:Link n)
    (he:frozen e=true):
    actualHeldNativeField w A g Ubar UF frozen z e=UF e:=by
  simp [actualHeldNativeField,he]

/-- A literal full physical read e depends only on its ACTUAL active
colors; omitted inactive colors are fixed zero, never independently
resampled. Two arbitrary unused-coordinate completions therefore
give the same numerical matrix on that physical link. -/
theorem actualHeldNativeField_local (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(z z':I→ℝ)(e:Link n)
    (he:∀i:I,(w.loc i).1=e→z i=z' i):
    actualHeldNativeField w A g Ubar UF frozen z e=
      actualHeldNativeField w A g Ubar UF frozen z' e:=by
  unfold actualHeldNativeField
  split
  · rfl
  · congr 2
    funext c
    unfold actualHeldCoordinate
    split
    · rename_i h
      rw [he (Classical.choose h) (congrArg Prod.fst (Classical.choose_spec h))]
    · rfl

/-- The used Z chart is literal restriction of full active variables.
Extend by ANY fixed values outside its actual U; all local reads whose
active colors belong to U coincide with the complete global chart. -/
def actualHeldCompletion (U:Finset I)(x:U→ℝ)(unused:I→ℝ):I→ℝ:=
  fun i=>if h:i∈U then x ⟨i,h⟩ else unused i

theorem actualHeldCompletion_same (U:Finset I)(x:U→ℝ)(u v:I→ℝ)(i:I)(hi:i∈U):
    actualHeldCompletion U x u i=actualHeldCompletion U x v i:=by
  simp [actualHeldCompletion,hi]

theorem actualHeldNativeField_used (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(U:Finset I)(x:U→ℝ)(u v:I→ℝ)(e:Link n)
    (he:∀i:I,(w.loc i).1=e→i∈U):
    actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion U x u) e=
      actualHeldNativeField w A g Ubar UF frozen (actualHeldCompletion U x v) e:=
  actualHeldNativeField_local w A g Ubar UF frozen _ _ e
    (fun i hi=>actualHeldCompletion_same U x u v i (he i hi))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHeldLocalPrecision_supply
#print axioms Step17Source.Occupied.HardTwo.actualHeldNativeField_local
#print axioms Step17Source.Occupied.HardTwo.actualHeldNativeField_used
