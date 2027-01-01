import Step05ActualFirstCorrectedJointPairBorel432
import Step05ActualFirstHeldCountableColorPathBorel432
import ActualFirstVariableSameXBank432

/-! Actual variable-m physical path leaf Borel: ordered Paper
transport including inverse predecessor and exact AP sign, whole
uncancelled color block through original radial cap, fixed lifted
Fourier coefficients from actual m. No smoothness of selector. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type*}[MeasurableSpace Z]{N M:ℕ+}{Read:Type}
variable (U:Z→Paper.GaugeField N)
variable (hU:∀e:Paper.Lattice N×Fin 4,Measurable (fun z=>U z e))

theorem actualFirstPaperTransportBorel432 (x:Paper.Lattice N)(p:List Step):
    Measurable (fun z=>actualOccupiedPaperTransport (U z) x p):=by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons a p ih=>
    cases a with
    | inl i=>exact (hU (x,i)).mul (ih (actualOccupiedPaperEnd x (.inl i)))
    | inr i=>exact (hU (x-Paper.unitStep i,i)).inv.mul (ih (actualOccupiedPaperEnd x (.inr i)))

theorem actualFirstPaperAdjointBorel432 (g:Z→Paper.SU2)(hg:Measurable g)(a b:Fin 3):
    Measurable (fun z=>Paper.adjoint (g z) a b):=by
  have hg':Measurable (fun z=>(g z).val):=continuous_subtype_val.measurable.comp hg
  unfold Paper.adjoint
  simp only [Matrix.of_apply]
  exact measurable_const.mul (continuous_trace.measurable.comp
    (measurable_const.mul ((hg'.mul measurable_const).mul (continuous_star.measurable.comp hg'))))

theorem actualFirstPaperTransportAdjointBorel432 (x:Paper.Lattice N)(p:List Step)(a b:Fin 3):
    Measurable (fun z=>Paper.adjoint (actualOccupiedPaperTransport (U z) x p) a b):=
  actualFirstPaperAdjointBorel432 _ (actualFirstPaperTransportBorel432 U hU x p) a b

theorem actualFirstBandCappedColorDifferenceBorel432 (x:Paper.Lattice N)(η K:ℝ)
    (p:ActualOccupiedTwoBandPaths)(a b:Fin 3):
    Measurable (fun z=>actualBandCappedDifference (U z) x η K p a b):=by
  have hD:∀i j:Fin 3,Measurable (fun z=>actualBandColorDifference (U z) x p i j):=fun i j=>
    (actualFirstPaperTransportAdjointBorel432 U hU x (actualBandJoinedRoute p) i j).sub
      (actualFirstPaperTransportAdjointBorel432 U hU x (actualBandComparisonRoute p) i j)
  have hS:Measurable (fun z=>actualBandColorHSsq (actualBandColorDifference (U z) x p)):=by
    unfold actualBandColorHSsq
    exact Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>(hD i j).norm.pow_const 2))
  have hπ:Measurable actualBareBlockProfile:=(actualBareBlockProfile_smooth 0).continuous.measurable
  unfold actualBandCappedDifference
  exact (Complex.measurable_ofReal.comp (hπ.comp (hS.div_const _))).mul (hD a b)

variable (z0:Z)

def actualFirstHeldVariableSmoothColumn432 (L m:ℕ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualFirstHeldCountableColorPath432 Z (SpinSite N) (SpinSite M) Read:=
  ⟨actualFirstVariableSmoothColorColumnBank L m (U z0) cut readMap stride a,
    fun z=> (actualFirstVariableSmoothColorColumnBank L m (U z) cut readMap stride a).coeff⟩

theorem actualFirstHeldVariableSmoothColumnBorel432 (L m:ℕ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    (actualFirstHeldVariableSmoothColumn432 U z0 L m cut readMap stride a (M:=M)).borel:=by
  intro x y p c d
  by_cases h:actualOccupiedPaperRouteEnd x.1 (actualFirstVariableRoute L m p)=actualSmoothRoot L y.1∧x.2=y.2
  · simpa only [actualFirstHeldVariableSmoothColumn432,actualFirstVariableSmoothColorColumnBank,if_pos h,
      Matrix.smul_apply,smul_eq_mul] using measurable_const.mul
        (actualFirstPaperTransportAdjointBorel432 U hU x.1 (actualFirstVariableRoute L m p) c d)
  · simpa [actualFirstHeldVariableSmoothColumn432,actualFirstVariableSmoothColorColumnBank,h] using
      (measurable_const : Measurable (fun _ :Z=>(0:ℂ)))

def actualFirstHeldVariableBandTransport432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualFirstHeldCountableColorPath432 Z (SpinSite N) (SpinSite N) Read:=
  ⟨actualFirstVariableBandColorTransportBank W hW m (U z0) cut readMap stride a,
    fun z=>(actualFirstVariableBandColorTransportBank W hW m (U z) cut readMap stride a).coeff⟩

theorem actualFirstHeldVariableBandTransportBorel432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    (actualFirstHeldVariableBandTransport432 U z0 W hW m cut readMap stride a).borel:=by
  intro x y p c d
  by_cases h:actualOccupiedPaperRouteEnd x.1 (actualOccupiedOrderedRoute p.1 p.2)=y.1
  · simpa only [actualFirstHeldVariableBandTransport432,actualFirstVariableBandColorTransportBank,
      actualFirstVariableBandBlockCoeff,if_pos h,Matrix.smul_apply,smul_eq_mul] using measurable_const.mul
        (actualFirstPaperTransportAdjointBorel432 U hU x.1 (actualOccupiedOrderedRoute p.1 p.2) c d)
  · simp [actualFirstHeldVariableBandTransport432,actualFirstVariableBandColorTransportBank,
      actualFirstVariableBandBlockCoeff,h]

def actualFirstHeldVariableBandError432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualFirstHeldCountableColorPath432 Z (SpinSite N) (SpinSite N) Read:=
  ⟨actualFirstVariableBandColorErrorBank W hW m (U z0) cut η K readMap stride a,
    fun z=>(actualFirstVariableBandColorErrorBank W hW m (U z) cut η K readMap stride a).coeff⟩

theorem actualFirstHeldVariableBandErrorBorel432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    (actualFirstHeldVariableBandError432 U z0 W hW m cut η K readMap stride a).borel:=by
  intro x y p c d
  by_cases h:actualOccupiedPaperRouteEnd x.1 (actualBandJoinedRoute p.1)=y.1
  · simpa only [actualFirstHeldVariableBandError432,actualFirstVariableBandColorErrorBank,
      actualFirstVariableBandBlockErrorCoeff,if_pos h,Matrix.smul_apply,smul_eq_mul] using measurable_const.mul
        (actualFirstBandCappedColorDifferenceBorel432 U hU x.1 η K p.1 c d)
  · simp [actualFirstHeldVariableBandError432,actualFirstVariableBandColorErrorBank,
      actualFirstVariableBandBlockErrorCoeff,h]

theorem actualFirstHeldVariableSmoothColumnAt432 (L m:ℕ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z:Z):
    (actualFirstHeldVariableSmoothColumn432 U z0 L m cut readMap stride a (M:=M)).at z=
      actualFirstVariableSmoothColorColumnBank L m (U z) cut readMap stride a:=rfl

theorem actualFirstHeldVariableBandTransportAt432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z:Z):
    (actualFirstHeldVariableBandTransport432 U z0 W hW m cut readMap stride a).at z=
      actualFirstVariableBandColorTransportBank W hW m (U z) cut readMap stride a:=rfl

theorem actualFirstHeldVariableBandErrorAt432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z:Z):
    (actualFirstHeldVariableBandError432 U z0 W hW m cut η K readMap stride a).at z=
      actualFirstVariableBandColorErrorBank W hW m (U z) cut η K readMap stride a:=rfl

def actualFirstHeldVariableBandProjection432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualFirstHeldCountableColorPath432 Z (SpinSite N) (SpinSite N) Read:=
  let A:=actualFirstHeldVariableBandTransport432 U z0 W hW m cut readMap stride a
  let E:=actualFirstHeldVariableBandError432 U z0 W hW m cut η K readMap stride a
  ActualFirstHeldCountableColorPath432.scale (1/2:ℂ)
    (ActualFirstHeldCountableColorPath432.add (ActualFirstHeldCountableColorPath432.const ActualCountableColorPath.one)
      (ActualFirstHeldCountableColorPath432.mul A
        (ActualFirstHeldCountableColorPath432.series actualBandBinomialCoefficient
          (ActualFirstHeldCountableColorPath432.pow E))))

theorem actualFirstHeldVariableBandProjectionBorel432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    (actualFirstHeldVariableBandProjection432 U z0 W hW m cut η K readMap stride a).borel:=by
  unfold actualFirstHeldVariableBandProjection432
  apply ActualFirstHeldCountableColorPath432.scale_borel
  apply ActualFirstHeldCountableColorPath432.add_borel _ _ (ActualFirstHeldCountableColorPath432.const_borel _)
  apply ActualFirstHeldCountableColorPath432.mul_borel _ _
    (actualFirstHeldVariableBandTransportBorel432 U hU z0 W hW m cut readMap stride a)
  apply ActualFirstHeldCountableColorPath432.series_borel
  intro n
  exact ActualFirstHeldCountableColorPath432.pow_borel _
    (actualFirstHeldVariableBandErrorBorel432 U hU z0 W hW m cut η K readMap stride a) n

theorem actualFirstHeldVariableBandProjectionAt432 (W:ℕ)(hW:0<W)(m:ℕ)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)(z:Z):
    (actualFirstHeldVariableBandProjection432 U z0 W hW m cut η K readMap stride a).at z=
      actualFirstVariableBandColorProjectionBank W hW m (U z) cut η K readMap stride a:=by
  simp only [actualFirstHeldVariableBandProjection432,actualFirstVariableBandColorProjectionBank,
    ActualFirstHeldCountableColorPath432.scale_at,ActualFirstHeldCountableColorPath432.add_at,
    ActualFirstHeldCountableColorPath432.const_at,ActualFirstHeldCountableColorPath432.mul_at,
    ActualFirstHeldCountableColorPath432.series_at,ActualFirstHeldCountableColorPath432.pow_at,
    actualFirstHeldVariableBandTransportAt432,actualFirstHeldVariableBandErrorAt432]


end
end Step17Source.Occupied.Marked
