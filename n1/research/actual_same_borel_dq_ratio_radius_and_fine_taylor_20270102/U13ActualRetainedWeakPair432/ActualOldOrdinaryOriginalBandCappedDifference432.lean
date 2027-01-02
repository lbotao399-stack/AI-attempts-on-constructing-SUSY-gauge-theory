import ActualOldOrdinaryOriginalBandTransportBank432
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
/-! Literal historical original grouped sign-square error:
two ordered routes versus same canonical total lift, entire color
difference before smooth cap Real.smoothTransition((4−HS²/scale)/3).
Actual native color matrix. Source exact cap formula (historical
ActualOccupiedBandGroupedError432); no Paper color-basis equality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
set_option maxHeartbeats 1300000
abbrev ActualOldOrdinaryTwoBandPaths432:=ActualOldOrdinaryBandPath432×ActualOldOrdinaryBandPath432
def actualOldOrdinaryBandTotalLift432(p:ActualOldOrdinaryTwoBandPaths432):LiftVector:=fun i=>p.1.1 i+p.2.1 i
def actualOldOrdinaryBandJoinedRoute432(p:ActualOldOrdinaryTwoBandPaths432):List Step:=
  actualOldOrdinaryOriginalBandOrderedRoute432 p.1++actualOldOrdinaryOriginalBandOrderedRoute432 p.2
def actualOldOrdinaryBandComparisonRoute432(p:ActualOldOrdinaryTwoBandPaths432):List Step:=
  canonicalRoute (actualOldOrdinaryBandTotalLift432 p)
def actualOldOrdinaryBandColorDifference432(N:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(x:Fin 4→ZMod N)
    (p:ActualOldOrdinaryTwoBandPaths432):ActualColorBlock:=
  adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x (actualOldOrdinaryBandJoinedRoute432 p))-
    adMatrix (actualOldOrdinaryOriginalPathTransport432 N U x (actualOldOrdinaryBandComparisonRoute432 p))
def actualOldOrdinaryBandHSsq432(A:ActualColorBlock):ℝ:=∑c:Fin 3,∑e:Fin 3,‖A c e‖^2
def actualOldOrdinaryBandDifferenceScale432(η K:ℝ)(p:ActualOldOrdinaryTwoBandPaths432):ℝ:=
  (K*η*(1+(actualOldOrdinaryBandJoinedRoute432 p).length)^2)^2
def actualOldOrdinaryBandBlockProfile432(z:ℝ):ℝ:=Real.smoothTransition ((4-z)/3)
def actualOldOrdinaryBandCappedDifference432(N:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(x:Fin 4→ZMod N)
    (η K:ℝ)(p:ActualOldOrdinaryTwoBandPaths432):ActualColorBlock:=
  let A:=actualOldOrdinaryBandColorDifference432 N U x p
  (actualOldOrdinaryBandBlockProfile432 (actualOldOrdinaryBandHSsq432 A/actualOldOrdinaryBandDifferenceScale432 η K p):ℂ)•A

theorem actualOldOrdinaryBandCappedDifferenceExact432(N:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(x:Fin 4→ZMod N)
    (η K:ℝ)(p:ActualOldOrdinaryTwoBandPaths432)
    (hscale:0<actualOldOrdinaryBandDifferenceScale432 η K p)
    (h:actualOldOrdinaryBandHSsq432 (actualOldOrdinaryBandColorDifference432 N U x p)≤actualOldOrdinaryBandDifferenceScale432 η K p):
    actualOldOrdinaryBandCappedDifference432 N U x η K p=actualOldOrdinaryBandColorDifference432 N U x p:=by
  unfold actualOldOrdinaryBandCappedDifference432 actualOldOrdinaryBandBlockProfile432
  dsimp only
  rw [Real.smoothTransition.one_of_one_le]
  · simp
  · have hh:actualOldOrdinaryBandHSsq432 (actualOldOrdinaryBandColorDifference432 N U x p)/actualOldOrdinaryBandDifferenceScale432 η K p≤1:=
      (div_le_iff₀ hscale).2 (by simpa using h)
    linarith
theorem actualOldOrdinaryBandHSsqEntry432(A:ActualColorBlock)(c e:Fin 3):‖A c e‖^2≤actualOldOrdinaryBandHSsq432 A:=by
  unfold actualOldOrdinaryBandHSsq432
  exact (Finset.single_le_sum (fun j _=>sq_nonneg (‖A c j‖)) (Finset.mem_univ e)).trans
    (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg (‖A i j‖))) (Finset.mem_univ c))
theorem actualOldOrdinaryBandCappedDifferencePrice432(N:ℕ)(U:((Fin 4→ZMod N)×Fin 4)→SU2)(x:Fin 4→ZMod N)
    (η K:ℝ)(hη:0<η)(hK:0<K)(p:ActualOldOrdinaryTwoBandPaths432)(c e:Fin 3):
    ‖actualOldOrdinaryBandCappedDifference432 N U x η K p c e‖≤
      2*K*η*(1+(actualOldOrdinaryBandJoinedRoute432 p).length)^2:=by
  let A:=actualOldOrdinaryBandColorDifference432 N U x p
  let b:ℝ:=K*η*(1+(actualOldOrdinaryBandJoinedRoute432 p).length)^2
  let z:=actualOldOrdinaryBandHSsq432 A/b^2
  let χ:=actualOldOrdinaryBandBlockProfile432 z
  have hb:0<b:=by unfold b;positivity
  have hχ:0≤χ:=Real.smoothTransition.nonneg _
  have hχ1:χ≤1:=Real.smoothTransition.le_one _
  rw [show 2*K*η*(1+(actualOldOrdinaryBandJoinedRoute432 p).length)^2=2*b by dsimp [b];ring]
  change ‖((χ:ℂ)•A) c e‖≤2*b
  rw [Matrix.smul_apply,smul_eq_mul]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hχ]
  by_cases h:χ=0
  · rw [h,zero_mul];positivity
  have hz:z<4:=by
    by_contra! hz
    apply h
    unfold χ actualOldOrdinaryBandBlockProfile432
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsq:‖A c e‖^2<4*b^2:=(actualOldOrdinaryBandHSsqEntry432 A c e).trans_lt
    ((div_lt_iff₀ (sq_pos_of_pos hb)).1 hz)
  have hA:‖A c e‖≤2*b:=by nlinarith [norm_nonneg (A c e)]
  exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hA
theorem actualOldOrdinaryBandCappedDifferenceFlat432(N:ℕ)(x:Fin 4→ZMod N)(η K:ℝ)(p:ActualOldOrdinaryTwoBandPaths432):
    actualOldOrdinaryBandCappedDifference432 N (fun _=>1) x η K p=0:=by
  unfold actualOldOrdinaryBandCappedDifference432 actualOldOrdinaryBandColorDifference432
  simp [actualOldOrdinaryOriginalFlatPathTransport432,adjoint_one]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandCappedDifferenceExact432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandHSsqEntry432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandCappedDifferencePrice432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryBandCappedDifferenceFlat432
