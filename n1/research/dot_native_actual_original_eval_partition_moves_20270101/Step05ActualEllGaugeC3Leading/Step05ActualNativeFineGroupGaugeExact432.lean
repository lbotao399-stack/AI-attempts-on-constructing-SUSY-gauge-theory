import Step05ActualNativeFineGaugeCovLeaf432
import Step05ActualNativeFineClassicalUnified432
import ActualOldNativeInputRoughMismatch432

/-! Actual original full unmasked fine group scalar gauge invariance.
The E row is the literal old absolute cover with all positive planes
and colors, and its norm is invariant by the actual real orthogonal
SU2 adjoint. No finite-cover replacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
variable (N:ℕ+)
local instance fineGroupGaugeN : NeZero N.val:=⟨N.ne_zero⟩

def rawTopOriginalActualEllValue432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(A:RawTopPhysicalPotential432 N.val)
    (e:Site N.val×HistTwo×Fin 3)(w:ℝ):ℝ:=
  ∑' p:HistTwo×LiftVector,
    rawTopOriginalEllCoeff432 steps row p.2 e.2.1 p.1*
      rawTopRealCovFaceValue432 A w e.1 (canonicalRoute p.2)
        (orderedFaceAxis p.1 0) (orderedFaceAxis p.1 1) e.2.2

def rawTopNativeGroupEllValue432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (U:Config N.val)(x:Site N.val)(p:HistTwo)(a:Fin 3):ℝ:=
  ∑'z:HistTwo×LiftVector,rawTopOriginalEllCoeff432 steps row z.2 p z.1*
    curvature (rawTopNativePhysicalCovFaceGroup432 U x (canonicalRoute z.2)
      (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1)) a

theorem rawTopNativeGroupEllRealRead432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (A:RawTopPhysicalPotential432 N.val)(x:Site N.val)(p:HistTwo)(a:Fin 3)(w:ℝ):
    rawTopOriginalActualEllValue432 N steps row A (x,p,a) w=
      rawTopNativeGroupEllValue432 N steps row (rawTopPhysicalRealFrame432 A w) x p a:=by
  unfold rawTopOriginalActualEllValue432 rawTopNativeGroupEllValue432
  simp_rw [rawTopNativePhysicalRealCovLeafRead432]

theorem rawTopNativeGroupEllSummable432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (U:Config N.val)(x:Site N.val)(p:HistTwo)(a:Fin 3):
    Summable (fun z:HistTwo×LiftVector=>rawTopOriginalEllCoeff432 steps row z.2 p z.1*
      curvature (rawTopNativePhysicalCovFaceGroup432 U x (canonicalRoute z.2)
        (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1)) a):=by
  have h:Summable (fun z:HistTwo×LiftVector=>|rawTopOriginalEllCoeff432 steps row z.2 p z.1|):=
    (summable_prod_of_nonneg (fun z:HistTwo×LiftVector=>abs_nonneg _)).mpr
      ⟨hAbs p,(hasSum_fintype _).summable⟩
  apply Summable.of_norm_bounded h
  intro z
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (actualOldNativeCompactCurvatureUnit432 _ a)

theorem rawTopNativeGroupEllGauge432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hAbs:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (U:Config N.val)(g:Site N.val→SU2)(x:Site N.val)(p:HistTwo):
    (fun a=>rawTopNativeGroupEllValue432 N steps row (actualOldLocalGaugeField432 g U) x p a)=
      actualOldNativeAdjointReal432 (g x)*ᵥ(fun a=>rawTopNativeGroupEllValue432 N steps row U x p a):=by
  funext a
  unfold rawTopNativeGroupEllValue432 Matrix.mulVec dotProduct
  simp_rw [rawTopNativePhysicalCovColorGauge432,Matrix.mulVec,dotProduct,Finset.mul_sum]
  have he(z:HistTwo×LiftVector)(b:Fin 3):
    rawTopOriginalEllCoeff432 steps row z.2 p z.1*(actualOldNativeAdjointReal432 (g x) a b*
      curvature (rawTopNativePhysicalCovFaceGroup432 U x (canonicalRoute z.2) (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1)) b)=
    actualOldNativeAdjointReal432 (g x) a b*(rawTopOriginalEllCoeff432 steps row z.2 p z.1*
      curvature (rawTopNativePhysicalCovFaceGroup432 U x (canonicalRoute z.2) (orderedFaceAxis z.1 0) (orderedFaceAxis z.1 1)) b):=by ring
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun b _=>(rawTopNativeGroupEllSummable432 N steps row hAbs U x p b).mul_left _)]
  simp_rw [tsum_mul_left]

theorem rawTopNativeOrthogonalSquared432(g:SU2)(v:Fin 3→ℝ):
    (∑a:Fin 3,((actualOldNativeAdjointReal432 g*ᵥv) a)^2)=∑a:Fin 3,(v a)^2:=by
  let R:=actualOldNativeAdjointReal432 g
  simp_rw [pow_two]
  change (R*ᵥv)⬝ᵥ(R*ᵥv)=v⬝ᵥv
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.mulVec_mulVec,actualOldNativeAdjointRealLeft432,Matrix.one_mulVec]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGroupEllGauge432
#print axioms Step17Source.Occupied.Marked.rawTopNativeOrthogonalSquared432
