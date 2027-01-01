import ActualOldCompactWeakStationaryExists432
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import ActualOldCompactZeroAngleDerivative432
import ActualOldCompactMeanAngleMin432
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ActualOldCompactMeanAngleZero432
import ActualOldSharedProtectedSiteGeometryCore432

/-! Actual original arbitrary compact minimizer no-antipode, meanzero and all-site stationary baseline, no rough inverse. -/

/-! Original physical principal-angle cut locus has a strict
negative symmetric directional slope. No differentiability at
the antipode is assumed. Use one actual unit Pauli direction. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

def actualOldCutLocusDirection432:Fin 3→ℝ:=Pi.single 0 1

theorem actualOldCutLocusDirectionSq432:∑c:Fin 3,actualOldCutLocusDirection432 c^2=1:=by
  simp [actualOldCutLocusDirection432,Fin.sum_univ_three,Pi.single_apply]

theorem actualOldCompactAntipodalMatrix432(u:SU2)(hu:angle u=Real.pi):
    fundamental u=-(1:Mat2):=by
  have hcos:(fundamental u 0 0).re=-1:=by rw [←nativeAngleCos u,hu,Real.cos_pi]
  have hnorm:=physicalUnitNorm u
  have h1:(fundamental u 0 0).im=0:=by
    nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
  have h2:(fundamental u 0 1).re=0:=by
    nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).im]
  have h3:(fundamental u 0 1).im=0:=by
    nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re]
  rw [actualOldCompactQuaternionForm432 u,hcos,h1,h2,h3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quat] 

theorem actualOldCutLocusExpScalar432(t:ℝ):
    (fundamental (actualFrameExpGroup (t • actualOldCutLocusDirection432)) 0 0).re=Real.cos t:=by
  have hs:∑c:Fin 3,(t • actualOldCutLocusDirection432) c^2=t^2:=by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,
      actualOldCutLocusDirectionSq432,mul_one]
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,hs,actualFrameCosSquareEval]
  simp [quat,Complex.mul_re,Complex.add_re,←Complex.ofReal_cos]

theorem actualOldCompactAntipodalAngle432(u:SU2)(hu:angle u=Real.pi)(t:ℝ)
    (ht:|t|≤Real.pi):
    angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)=Real.pi-|t|:=by
  unfold angle
  rw [fund_mul,actualOldCompactAntipodalMatrix432 u hu,mul_neg,mul_one,Matrix.neg_apply,Complex.neg_re,
    actualOldCutLocusExpScalar432,Real.arccos_neg]
  rw [←Real.cos_abs t,Real.arccos_cos (abs_nonneg _) ht]

def actualOldCompactSymAngle432(u:SU2)(t:ℝ):ℝ:=
  if angle u=Real.pi then 2*(Real.pi-t)^2 else
    angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2+
      angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2

theorem actualOldCompactSymAngleEq432(u:SU2)(t:ℝ)(ht0:0≤t)(ht1:t≤Real.pi):
    actualOldCompactSymAngle432 u t=
      angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2+
      angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2:=by
  unfold actualOldCompactSymAngle432
  split
  · rename_i hu
    rw [actualOldCompactAntipodalAngle432 u hu t (by simpa [abs_of_nonneg ht0] using ht1),
      actualOldCompactAntipodalAngle432 u hu (-t) (by simpa [abs_of_nonneg ht0] using ht1),abs_neg,abs_of_nonneg ht0]
    ring
  · rfl

theorem actualOldCompactSymAngleDerivative432(u:SU2):
    HasDerivAt (actualOldCompactSymAngle432 u)
      (if angle u=Real.pi then -4*Real.pi else 0) 0:=by
  unfold actualOldCompactSymAngle432
  by_cases hu:angle u=Real.pi
  · simp only [if_pos hu]
    have h1:HasDerivAt (fun t:ℝ=>Real.pi-t) (-1) 0:=(hasDerivAt_id' (0:ℝ)).const_sub Real.pi
    have hh:=(h1.pow 2).const_mul (2:ℝ)
    change HasDerivAt (fun t:ℝ=>2*(Real.pi-t)^2)
      (2*((2:ℝ)*(Real.pi-0)^(2-1)*(-1))) 0 at hh
    rw [show (2*((2:ℝ)*(Real.pi-0)^(2-1)*(-1)))= -4*Real.pi by ring] at hh
    exact hh
  · simp only [if_neg hu]
    have hθ:angle u<Real.pi:=lt_of_le_of_ne (Real.arccos_le_pi _) hu
    have hc:=actualOldCompactChordLtTwoFromAngle432 u hθ
    let a:ℝ:=2*∑c:Fin 3,actualOldCutLocusDirection432 c*actualOldCompactLogVector432 u c
    have h:HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2) a 0:=
      actualOldCompactAngleSquareDerivative432 u actualOldCutLocusDirection432 hc
    have hn:HasDerivAt (fun t:ℝ=> -t) (-1) 0:=hasDerivAt_neg' (0:ℝ)
    have hbase:HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2) a ((fun t:ℝ=> -t) 0):=by simpa using h
    have hneg:HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2) (-a) 0:=by
      simpa [Function.comp_def] using hbase.comp 0 hn
    have hh:=h.add hneg
    change HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • actualOldCutLocusDirection432)*u)^2+
      angle (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*u)^2) (a+(-a)) 0 at hh
    simpa only [add_neg_cancel] using hh

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactSymAngleDerivative432


/-! A genuine actual finite common-left squared-angle minimum
cannot contain any antipodal compact SU2 site. Use its exact
symmetric derivative on the positive interval, not an illegal
ordinary derivative of angle at the antipode. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactMeanMinNoAntipode432(h:I→SU2)(c:SU2)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (i:I):angle (c*h i)≠Real.pi:=by
  let f:ℝ→ℝ:=fun t=>∑j:I,actualOldCompactSymAngle432 (c*h j) t
  let d:I→ℝ:=fun j=>if angle (c*h j)=Real.pi then -4*Real.pi else 0
  have hd:HasDerivAt f (∑j:I,d j) 0:=by
    unfold f
    apply HasDerivAt.fun_sum
    intro j _
    exact actualOldCompactSymAngleDerivative432 (c*h j)
  have heq:∀t:ℝ,0≤t→t≤1→f t=
      actualOldCompactMeanAngleCost432 h (actualFrameExpGroup (t • actualOldCutLocusDirection432)*c)+
      actualOldCompactMeanAngleCost432 h (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*c):=by
    intro t ht0 ht1
    unfold f actualOldCompactMeanAngleCost432
    simp_rw [actualOldCompactSymAngleEq432 _ t ht0 (ht1.trans (by linarith [Real.one_le_pi_div_two]))]
    rw [Finset.sum_add_distrib]
    simp [mul_assoc]
  have h0:f 0=2*actualOldCompactMeanAngleCost432 h c:=by
    rw [heq 0 (by norm_num) (by norm_num)]
    simp [actualOldFrameExpGroupZero432] <;> ring
  have hloc:IsLocalMinOn f (Set.Icc 0 1) 0:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨ht0,ht1⟩:=ht
    rw [h0,heq t ht0 ht1]
    linarith [hmin (actualFrameExpGroup (t • actualOldCutLocusDirection432)*c),
      hmin (actualFrameExpGroup ((-t) • actualOldCutLocusDirection432)*c)]
  have ht:(1:ℝ)∈posTangentConeAt (Set.Icc 0 1) (0:ℝ):=by
    apply mem_posTangentConeAt_of_segment_subset
    simp only [zero_add,segment_eq_Icc zero_le_one]
    exact Set.Subset.rfl
  have hn:=hloc.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt ht
  have hn':0≤∑j:I,d j:=by simpa [ContinuousLinearMap.toSpanSingleton_apply] using hn
  intro hcontra
  have hle:(∑j:I,d j)≤∑j:I,if j=i then -4*Real.pi else 0:=by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj:j=i
    · subst j
      simp [d,hcontra]
    · simp only [if_neg hj]
      unfold d
      split <;> linarith [Real.pi_pos]
  simp at hle
  linarith [Real.pi_pos]

theorem actualOldCompactMeanMinChordLtTwo432(h:I→SU2)(c:SU2)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (i:I):chord (c*h i)<2:=
  actualOldCompactChordLtTwoFromAngle432 _
    (lt_of_le_of_ne (Real.arccos_le_pi _) (actualOldCompactMeanMinNoAntipode432 h c hmin i))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactMeanMinNoAntipode432


/-! Original arbitrary compact minimizing branch has a genuine
mean-zero stationary logarithmic representative in its own orbit.
No weakness, Hessian invertibility or predictor nonzero asserted. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]

theorem actualOldCompactStationaryGivenMinAll432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)
    (hmin:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) q):
    ∃c:SU2,∃z:FrameVec I,
      (∀i,actualFrameExpGroup (fun d=>z (i,d))=c*h i)∧
      (∀c:Fin 3,∑i:I,z (i,c)=0)∧
      (∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
        totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) q)∧
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  obtain ⟨c,hangle⟩:=actualOldCompactMeanAngleMinExists432 h
  let f:=fun i:I=>c*h i
  have hfsmall:∀i,chord (f i)<2:=actualOldCompactMeanMinChordLtTwo432 h c hangle
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (f p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=f i:=fun i=>
    actualOldCompactLogExp432 (f i) (hfsmall i)
  have hz:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>
    actualOldCompactMeanAngleZero432 h c hangle hfsmall d
  have hcost:totalCost W (fun _=>1/24) f=totalCost W (fun _=>1/24) h:=
    actualOldCompactCostCommonLeft432 W (fun _=>1/24) h c
  have hzmin:∀q:I→SU2,totalCost W (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost W (fun _=>1/24) q:=by
    intro q
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=f from funext hexp,hcost]
    exact hmin q
  exact ⟨c,z,hexp,hz,hzmin,actualOldCompactMinStationaryFromLogs432 U r lift σ z hzmin hz⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactStationaryGivenMinAll432


/-! Actual arbitrary physical compact frame minimum yields a
meanzero original log stationary witness on every finite site.
No weak-H or nonzero predictor assertion for rough sites. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]

structure ActualOldCompactStationaryAllWitness432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder) where
  z:FrameVec I
  meanzero:∀c:Fin 3,∑i:I,z (i,c)=0
  minimum:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) q
  stationary:actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0

def actualOldCompactStationaryAllWitness432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder):ActualOldCompactStationaryAllWitness432 U r lift σ:=by
  let hc:=actualOldCompactFrameMinExists432 (actualOldOrderedCompactBasedPair432 U
    (actualOrderedFrameTable r lift σ)) (fun _=>1/24)
  let h:=Classical.choose hc
  have hmin:=Classical.choose_spec hc
  let hh:=actualOldCompactStationaryGivenMinAll432 U r lift σ h hmin
  let hz:=Classical.choose_spec hh
  let z:=Classical.choose hz
  have hzs:=Classical.choose_spec hz
  exact ⟨z,hzs.2.1,hzs.2.2.1,hzs.2.2.2⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactStationaryAllWitness432


/-! Every genuine original site in the shared physical geometry
has one actual global compact minimizing log stationary witness.
Use only as outside baseline; selected weak sites use the true
local weak common-gauge witness instead. No rough nonzero solver. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
set_option maxHeartbeats 400000
noncomputable section
variable (N M:ℕ+)(L J:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T0:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
variable (hL:0<L)(hNM:N.val=L*M.val)(U:Config N.val)
local notation "root" y=>fineCenter L hL hNM y
local notation "W" y=>actualOrderedFrameTable (root y) T0.lift (T0.order y)

def actualOldCompactAllSiteWitness432(y:Site M.val):
    ActualOldCompactStationaryAllWitness432 U (root y) T0.lift (T0.order y):=
  actualOldCompactStationaryAllWitness432 U (root y) T0.lift (T0.order y)

def actualOldCompactAllSiteTable432:ActualFirstSharedProtectedSiteTable432 N M L J (I:=I):=
  {T0 with z:=fun y=>(actualOldCompactAllSiteWitness432 N M L J T0 hL hNM U y).z}

theorem actualOldCompactAllSiteStationary432(y:Site M.val):
    actualFrameY U (W y) 0 ((actualOldCompactAllSiteTable432 N M L J T0 hL hNM U).z y)=0:=
  (actualOldCompactAllSiteWitness432 N M L J T0 hL hNM U y).stationary
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactAllSiteStationary432
