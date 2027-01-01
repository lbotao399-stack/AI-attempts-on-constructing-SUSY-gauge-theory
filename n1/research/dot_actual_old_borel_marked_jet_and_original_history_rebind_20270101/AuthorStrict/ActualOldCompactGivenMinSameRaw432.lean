import ActualFrameExpFirstTangent432
import ActualFramePairChordSquare432
import ActualOldFrameExpGroupCore432
import ActualOldFrameYGauge432
import ActualOldOrderedFrameRouteCertificate432
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import OriginalActualFrameRowMinimizer851
import OriginalActualRepairCompactAngle851

/-! Coimport-safe exact donor body concatenation: compact cost definitions imported from original full donor; no redeclaration. -/

/-! Exact source body ActualOldOrderedCompactMinExists432 -/

/-! Existence of the literal original compact frame minimizer,
finite actual SU2 product, true complete pair objective. This
does not assert uniqueness, small log, or selected-chart
population. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]

theorem actualOldCompactFundamentalContinuous432:
    Continuous (fundamental:SU2→Mat2):=by
  unfold fundamental ActualSU2HaarU01.mat
  exact continuous_subtype_val.comp continuous_subtype_val

theorem actualOldCompactChordContinuous432:Continuous (chord:SU2→ℝ):=by
  unfold chord traceReal Matrix.trace
  apply Real.continuous_sqrt.comp
  apply continuous_const.sub
  apply Complex.continuous_re.comp
  apply continuous_finset_sum
  intro i _
  exact (continuous_apply i).comp ((continuous_apply i).comp actualOldCompactFundamentalContinuous432)

theorem actualOldCompactSelectedPairContinuous432 (W:I→I→J→SU2)(w:J→ℝ)(i j:I):
    Continuous (fun h:I→SU2=>pairCost W w h i j):=by
  unfold pairCost
  apply continuous_finset_sum
  intro o _
  apply continuous_const.mul
  apply Continuous.pow _ 2
  apply actualOldCompactChordContinuous432.comp
  exact ((continuous_apply i).mul continuous_const).mul ((continuous_apply j).inv)

theorem actualOldCompactSelectedTotalContinuous432 (W:I→I→J→SU2)(w:J→ℝ):
    Continuous (fun h:I→SU2=>totalCost W w h):=by
  unfold totalCost
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact actualOldCompactSelectedPairContinuous432 W w i j

theorem actualOldCompactFrameMinExists432(W:I→I→J→SU2)(w:J→ℝ):
    ∃h:I→SU2,∀f,totalCost W w h≤totalCost W w f:=by
  obtain ⟨h,_,hh⟩:=
    isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ:Set (I→SU2)).Nonempty)
      (actualOldCompactSelectedTotalContinuous432 W w).continuousOn
  exact ⟨h,fun f=>hh (Set.mem_univ f)⟩
end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldCompactFrameMinExists432

/-! Exact source body ActualOldCompactFrameCostGauge432 -/

/-! Actual compact complete pair objective is invariant under
independent gauge value at each physical sampled site. Common
left frame factor cancels in rooted connector. No assumption
that J-fold protected members lie inside one parent cell. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]

def actualOldPairGauge432(g:I→SU2)(W:I→I→J→SU2):I→I→J→SU2:=
  fun i j o=>g i*W i j o*(g j)⁻¹

def actualOldFrameGauge432(g:I→SU2)(c:SU2)(h:I→SU2):I→SU2:=
  fun i=>c*h i*(g i)⁻¹

theorem actualOldPairCostGauge432(g:I→SU2)(c:SU2)(W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i j:I):
    pairCost (actualOldPairGauge432 g W) w (actualOldFrameGauge432 g c h) i j=
      pairCost W w h i j:=by
  unfold pairCost
  apply Finset.sum_congr rfl
  intro o ho
  have he:(actualOldFrameGauge432 g c h i)*(actualOldPairGauge432 g W i j o)*
      (actualOldFrameGauge432 g c h j)⁻¹=
        c*(h i*W i j o*(h j)⁻¹)*c⁻¹:=by
    unfold actualOldFrameGauge432 actualOldPairGauge432
    group
  rw [he,chordConj]

theorem actualOldTotalCostGauge432(g:I→SU2)(c:SU2)(W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2):
    totalCost (actualOldPairGauge432 g W) w (actualOldFrameGauge432 g c h)=totalCost W w h:=by
  unfold totalCost
  simp_rw [actualOldPairCostGauge432]

theorem actualOldFrameGaugeInverse432(g:I→SU2)(c:SU2)(h:I→SU2):
    actualOldFrameGauge432 g c (fun i=>c⁻¹*h i*g i)=h:=by
  funext i
  unfold actualOldFrameGauge432
  group

theorem actualOldTotalCostGaugeMinimum432(g:I→SU2)(c:SU2)(W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)
    (hm:∀f,totalCost W w h≤totalCost W w f):
    ∀f,totalCost (actualOldPairGauge432 g W) w (actualOldFrameGauge432 g c h)≤
      totalCost (actualOldPairGauge432 g W) w f:=by
  intro f
  rw [actualOldTotalCostGauge432,←actualOldFrameGaugeInverse432 g c f,actualOldTotalCostGauge432]
  exact hm _

theorem actualOldRootedFrameGauge432(g:I→SU2)(c:SU2)(h:I→SU2)(r s:I):
    (actualOldFrameGauge432 g c h r)⁻¹*actualOldFrameGauge432 g c h s=
      g r*((h r)⁻¹*h s)*(g s)⁻¹:=by
  unfold actualOldFrameGauge432
  group

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldTotalCostGaugeMinimum432
#print axioms XuGap.ActualFrameRowMinimizer851.actualOldRootedFrameGauge432

/-! Exact source body ActualOldOrderedCompactMinRootChord432 -/

/-! Genuine original ordered compact frame minimum near the flat
local gauge. Every actual based pair residual is small because
all weights 1/24 are positive. The original actual normalized
root frame is close without assuming a separately fitted log. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeQuaternionChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOldOrderedCompactBasedPair432(U:Config n)(W:ActualFramePairRoutes n I FrameOrder)
    (i j:I)(o:FrameOrder):SU2:=
  actualFramePathGroup432 U 0 W.root (W.preliminary i)*
    actualFramePathGroup432 U 0 (W.site i) (W.pair i j o)*
    actualFramePathGroup432 U 0 (endSigned W.root (W.preliminary j))
      (reverseGaugeRoute (W.preliminary j))

theorem actualOldOrderedCompactMinResidual432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hmin:∀f,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) f)
    (i j:I)(o:FrameOrder):
    chord (h i*actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o*(h j)⁻¹)
      ≤ Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)*ε:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  let ω:FrameOrder→ℝ:=fun _=>1/24
  let c:=pairCost W ω h
  have hcn:∀i j,0≤c i j:=by
    intro a b; unfold c pairCost ω
    exact Finset.sum_nonneg (fun _ _=>by positivity)
  have h1:ω o*chord (h i*W i j o*(h j)⁻¹)^2≤c i j:=by
    unfold c pairCost
    exact Finset.single_le_sum (f:=fun p=>ω p*chord (h i*W i j p*(h j)⁻¹)^2)
      (fun p _=>mul_nonneg (by dsimp [ω];norm_num) (sq_nonneg _)) (Finset.mem_univ o)
  have h2:c i j≤∑b,c i b:=Finset.single_le_sum (fun b _=>hcn i b) (Finset.mem_univ j)
  have h3:(∑b,c i b)≤totalCost W ω h:=by
    unfold totalCost
    exact Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>hcn a b)) (Finset.mem_univ i)
  have h4:totalCost W ω (fun _=>1)≤((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)*(1/24)*ε^2:=by
    unfold totalCost pairCost ω
    simp only [one_mul,inv_one,mul_one]
    calc
      _≤∑a:I,∑b:I,∑p:FrameOrder,(1/24:ℝ)*ε^2:=by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        apply Finset.sum_le_sum
        intro p _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) hε).mpr (hW a b p)
      _=_:=by simp [pow_two];ring
  have hh:=(((h1.trans h2).trans h3).trans (hmin (fun _=>1))).trans h4
  dsimp [ω] at hh
  have hs:chord (h i*W i j o*(h j)⁻¹)^2≤
      ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)*ε^2:=by linarith
  have hr:0≤(Fintype.card I:ℝ)^2*Fintype.card FrameOrder:=by positivity
  have hp:0≤Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)*ε:=mul_nonneg (Real.sqrt_nonneg _) hε
  have hq:(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)*ε)^2=
      ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)*ε^2:=by rw [mul_pow,Real.sq_sqrt hr]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) hp).mp (hs.trans_eq hq.symm)

theorem actualOldOrderedCompactMinRootChord432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hmin:∀f,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) f)
    (r0 i:I):
    chord ((h r0)⁻¹*h i)≤(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  let o:FrameOrder:=1
  have hres:=actualOldOrderedCompactMinResidual432 U r lift σ h ε hε hW hmin i r0 o
  have he:(h i)*(h r0)⁻¹=(h i*W i r0 o*(h r0)⁻¹)*(h r0*(W i r0 o)⁻¹*(h r0)⁻¹):=by group
  have hconj:chord ((h r0)⁻¹*h i)=chord (h i*(h r0)⁻¹):=by
    have hh:=chordConj ((h r0)⁻¹*h i) (h r0)
    rw [show h r0*((h r0)⁻¹*h i)*(h r0)⁻¹=h i*(h r0)⁻¹ by group] at hh
    exact hh.symm
  rw [hconj,he]
  calc
    _≤chord (h i*W i r0 o*(h r0)⁻¹)+chord (h r0*(W i r0 o)⁻¹*(h r0)⁻¹):=nativeChordMul _ _
    _=chord (h i*W i r0 o*(h r0)⁻¹)+chord (W i r0 o):=by rw [chordConj,chordInv]
    _≤(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε:=by
      have hw:=hW i r0 o
      dsimp [W] at *
      linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactMinRootChord432

/-! Exact source body ActualOldCompactRootAngleBound432 -/

/-! Exact original real compact near-identity angle bound and
small root frame radius under the literal complete compact
minimizing objective. All unitary branches obey the chord bound. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section

theorem actualOldCompactAngleLeChord432(u:SU2):
    angle u≤(Real.pi/2)*chord u:=by
  have hθ0:0≤angle u:=Real.arccos_nonneg _
  have hθπ:angle u≤Real.pi:=Real.arccos_le_pi _
  have hs0:0≤Real.sin (angle u/2):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hs:chord u=2*Real.sin (angle u/2):=by
    have hch:=chord_sq u
    rw [←nativeAngleCos u] at hch
    have hh:=Real.cos_two_mul (angle u/2)
    rw [show 2*(angle u/2)=angle u by ring] at hh
    have hc0:0≤chord u:=Real.sqrt_nonneg _
    apply (sq_eq_sq₀ hc0 (by positivity : 0≤2*Real.sin (angle u/2))).mp
    nlinarith [Real.sin_sq_add_cos_sq (angle u/2)]
  have hc:=Real.mul_le_sin (x:=angle u/2) (by linarith) (by linarith)
  have hcp:=mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  have he:Real.pi*(2/Real.pi*(angle u/2))=angle u:=by field_simp
  rw [he] at hcp
  rw [hs]
  linarith

variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldOrderedCompactMinRootAngle432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hmin:∀f,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) f)
    (r0 i:I):
    angle ((h r0)⁻¹*h i)≤(Real.pi/2)*(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε:=by
  calc
    _≤(Real.pi/2)*chord ((h r0)⁻¹*h i):=actualOldCompactAngleLeChord432 _
    _≤(Real.pi/2)*((Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε):=
      mul_le_mul_of_nonneg_left
        (actualOldOrderedCompactMinRootChord432 U r lift σ h ε hε hW hmin r0 i) (by positivity)
    _=_:=by ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactMinRootAngle432

/-! Exact source body ActualOldCompactMeanAngleMin432 -/

/-! Physical compact minimum has a common-left representative
minimizing sum of squared principal physical angles. This only
fixes the common-left redundancy, preserving actual original
pair cost. Small weak angle bounds are not independent fits. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualOldCompactMeanAngleCost432(h:I→SU2)(c:SU2):ℝ:=
  ∑i,(angle (c*h i))^2

theorem actualOldCompactAngleContinuous432:Continuous (angle:SU2→ℝ):=by
  unfold angle
  exact Real.continuous_arccos.comp (Complex.continuous_re.comp
    ((continuous_apply 0).comp ((continuous_apply 0).comp actualOldCompactFundamentalContinuous432)))

theorem actualOldCompactMeanAngleCostContinuous432(h:I→SU2):
    Continuous (actualOldCompactMeanAngleCost432 h):=by
  unfold actualOldCompactMeanAngleCost432
  apply continuous_finset_sum
  intro i _
  exact (actualOldCompactAngleContinuous432.comp (continuous_id.mul continuous_const)).pow 2

theorem actualOldCompactMeanAngleMinExists432(h:I→SU2):
    ∃c:SU2,∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q:=by
  obtain ⟨c,_,hc⟩:=isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ:Set SU2).Nonempty)
    (actualOldCompactMeanAngleCostContinuous432 h).continuousOn
  exact ⟨c,fun q=>hc (Set.mem_univ q)⟩

theorem actualOldCompactMeanAngleMinBound432(h:I→SU2)(c:SU2)(d:ℝ)(hd:0≤d)
    (hsmall:∀i,angle (h i)≤d)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)(i:I):
    angle (c*h i)≤Real.sqrt (Fintype.card I:ℝ)*d:=by
  have h0:angle (c*h i)^2≤actualOldCompactMeanAngleCost432 h c:=by
    unfold actualOldCompactMeanAngleCost432
    exact Finset.single_le_sum (f:=fun j=>angle (c*h j)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  have h1:actualOldCompactMeanAngleCost432 h 1≤(Fintype.card I:ℝ)*d^2:=by
    unfold actualOldCompactMeanAngleCost432
    calc
      _≤∑i:I,d^2:=by
        apply Finset.sum_le_sum
        intro j _
        rw [one_mul]
        exact (sq_le_sq₀ (Real.arccos_nonneg _) hd).mpr (hsmall j)
      _=_:=by simp
  have hh:angle (c*h i)^2≤(Real.sqrt (Fintype.card I:ℝ)*d)^2:=by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact (h0.trans (hmin 1)).trans h1
  exact (sq_le_sq₀ (Real.arccos_nonneg _) (by positivity)).mp hh

variable {n:ℕ}[NeZero n]
theorem actualOldOrderedCompactMeanAngleMin432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(h:I→SU2)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hmin:∀f,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) f)(r0:I):
    ∃c:SU2,
      (∀q:SU2,actualOldCompactMeanAngleCost432 (fun i=>(h r0)⁻¹*h i) c≤
        actualOldCompactMeanAngleCost432 (fun i=>(h r0)⁻¹*h i) q)∧
      ∀i,angle (c*((h r0)⁻¹*h i))≤
        Real.sqrt (Fintype.card I:ℝ)*((Real.pi/2)*(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε):=by
  obtain ⟨c,hc⟩:=actualOldCompactMeanAngleMinExists432 (fun i=>(h r0)⁻¹*h i)
  exact ⟨c,hc,fun i=>actualOldCompactMeanAngleMinBound432
    (fun i=>(h r0)⁻¹*h i) c _ (by positivity)
      (actualOldOrderedCompactMinRootAngle432 U r lift σ h ε hε hW hmin r0) hc i⟩
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactMeanAngleMin432

/-! Exact source body ActualOldCompactRootLog432 -/

/-! Literal actual SU2 small logarithm, compatible with the
original entire physical frame exp. Root-relative compact
minimizer admits these small logs on the genuine chord<2
branch. No assertion mean-zero selected chart uniqueness. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section

def actualOldCompactLogVector432(u:SU2):Fin 3→ℝ:=
  fun c=>(angle u/Real.sin (angle u))*
    (![ (fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im ]:Fin 3→ℝ) c

theorem actualOldCompactQuaternionForm432(u:SU2):
    fundamental u=quat (fundamental u 0 0).re (fundamental u 0 0).im
      (fundamental u 0 1).re (fundamental u 0 1).im:=by
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  change fundamental u=quat z.re z.im w.re w.im
  have hu:fundamental u=!![z,w;-star w,star z]:=fundamental_form u
  rw [hu]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
      simp [quat,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem actualOldCompactLogVectorSq432(u:SU2)(hu:chord u<2):
    ∑c:Fin 3,actualOldCompactLogVector432 u c^2=(angle u)^2:=by
  let θ:=angle u
  have hθ0:0≤θ:=Real.arccos_nonneg _
  have hθπ:θ<Real.pi:=angleLtPi u hu
  have hphys:=physicalUnitNorm u
  rw [←nativeAngleCos u] at hphys
  have hsin:Real.sin θ^2=(fundamental u 0 0).im^2+
      (fundamental u 0 1).re^2+(fundamental u 0 1).im^2:=by
    dsimp [θ]
    nlinarith [Real.sin_sq_add_cos_sq (angle u)]
  unfold actualOldCompactLogVector432
  change ∑c:Fin 3,((θ/Real.sin θ)*
    (![ (fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im ]:Fin 3→ℝ) c)^2=θ^2
  by_cases hθ:θ=0
  · simp [hθ]
  · have hsn:(Real.sin θ)≠0:=(Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθ)) hθπ).ne'
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    calc
      _=(θ/Real.sin θ)^2*((fundamental u 0 0).im^2+
          (fundamental u 0 1).re^2+(fundamental u 0 1).im^2):=by ring
      _=(θ/Real.sin θ)^2*Real.sin θ^2:=by rw [hsin]
      _=θ^2:=by field_simp

theorem actualOldCompactLogExp432(u:SU2)(hu:chord u<2):
    actualFrameExpGroup (actualOldCompactLogVector432 u)=u:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (actualOldCompactLogVector432 u))=fundamental u
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,actualOldCompactLogVectorSq432 u hu]
  let θ:=angle u
  have hθ0:0≤θ:=Real.arccos_nonneg _
  have hθπ:θ<Real.pi:=angleLtPi u hu
  by_cases hθ:θ=0
  · have hcos: (fundamental u 0 0).re=1:=by
      rw [←nativeAngleCos u]
      change Real.cos θ=1;rw [hθ,Real.cos_zero]
    have hh:=physicalUnitNorm u
    have hvi:(fundamental u 0 0).im=0:=by nlinarith [sq_nonneg (fundamental u 0 1).re,sq_nonneg (fundamental u 0 1).im]
    have hvr:(fundamental u 0 1).re=0:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).im]
    have hva:(fundamental u 0 1).im=0:=by nlinarith [sq_nonneg (fundamental u 0 0).im,sq_nonneg (fundamental u 0 1).re]
    change quat (actualFrameCosSeries (θ^2)) _ _ _=fundamental u
    rw [hθ]
    rw [actualOldCompactQuaternionForm432 u,hcos,hvi,hvr,hva]
    have hzero:actualFrameCosSeries 0=1:=by simpa using actualFrameCosSquareEval 0
    simp [actualOldCompactLogVector432,show angle u=0 from hθ,hzero]
  · have hs0:Real.sin θ≠0:=(Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ0 (Ne.symm hθ)) hθπ).ne'
    rw [actualFrameCosSquareEval,actualFrameSincSquareEval _ hθ]
    have he: (Real.sin θ/θ)*(θ/Real.sin θ)=1:=by field_simp
    rw [actualOldCompactQuaternionForm432 u,←nativeAngleCos u]
    simp only [actualOldCompactLogVector432,←mul_assoc]
    change quat (Real.cos θ)
      ((Real.sin θ/θ)*(θ/Real.sin θ)*_) ((Real.sin θ/θ)*(θ/Real.sin θ)*_) ((Real.sin θ/θ)*(θ/Real.sin θ)*_)=_
    rw [he]
    simp [θ]

theorem actualOldCompactLogCoordLeAngle432(u:SU2)(hu:chord u<2)(c:Fin 3):
    |actualOldCompactLogVector432 u c|≤angle u:=by
  have hh:=actualOldCompactLogVectorSq432 u hu
  have hc:(actualOldCompactLogVector432 u c)^2≤
      ∑d:Fin 3,(actualOldCompactLogVector432 u d)^2:=
    Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ c)
  rw [hh,←sq_abs] at hc
  exact (sq_le_sq₀ (abs_nonneg _) (Real.arccos_nonneg _)).mp hc
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogExp432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogCoordLeAngle432

/-! Exact source body ActualOldCompactAngleScalarDerivative432 -/

/-! Original physical quaternion scalar derivative under genuine
common-left exp(tX), with exact physical iPauli component order. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section

def actualOldCompactVector432(u:SU2):Fin 3→ℝ:=
  ![(fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im]

theorem actualOldCompactScalarLieProduct432(u:SU2)(X:Fin 3→ℝ):
    ((actualFrameLie X*fundamental u) 0 0).re=
      -∑c:Fin 3,X c*actualOldCompactVector432 u c:=by
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  have hu:fundamental u=!![z,w;-star w,star z]:=fundamental_form u
  simp only [actualOldCompactVector432,Fin.sum_univ_three]
  change ((actualFrameLie X*fundamental u) 0 0).re=
      -(X 0*w.im+X 1*w.re+X 2*z.im)
  rw [hu]
  simp [actualFrameLie,Fin.sum_univ_three,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.smul_apply,colorBasis,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  ring

theorem actualOldCompactScalarLeftExpDerivative432(u:SU2)(X:Fin 3→ℝ):
    HasDerivAt (fun t:ℝ=>(fundamental (actualFrameExpGroup (t • X)*u) 0 0).re)
      (-∑c:Fin 3,X c*actualOldCompactVector432 u c) 0:=by
  have hv:∀c,HasDerivAt (fun t:ℝ=>(t • X) c) (X c) 0:=by
    intro c
    simpa [Pi.smul_apply,smul_eq_mul] using (hasDerivAt_id 0).mul_const (X c)
  have he:∀j:Fin 2,HasDerivAt (fun t:ℝ=>actualFrameExp (t • X) 0 j)
      (actualFrameLie X 0 j) 0:=fun j=>actualFrameExpFirstTangent432 (fun t=>t • X) X (by simp) hv 0 j
  have hs:HasDerivAt (fun t:ℝ=>∑j:Fin 2,actualFrameExp (t • X) 0 j*fundamental u j 0)
      (∑j:Fin 2,actualFrameLie X 0 j*fundamental u j 0) 0:=by
    apply HasDerivAt.fun_sum
    intro j _
    exact (he j).mul_const _
  have hr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  rw [show (-∑c:Fin 3,X c*actualOldCompactVector432 u c)=((actualFrameLie X*fundamental u) 0 0).re from
    (actualOldCompactScalarLieProduct432 u X).symm]
  have hfun:(⇑Complex.reCLM ∘ fun t:ℝ=>∑j:Fin 2,actualFrameExp (t • X) 0 j*fundamental u j 0)=
      (fun t:ℝ=>(fundamental (actualFrameExpGroup (t • X)*u) 0 0).re):=by
    funext t
    simp [Function.comp_def,fund_mul,actualFrameExpGroupMatrix,Matrix.mul_apply]
  rw [hfun] at hr
  exact hr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactScalarLeftExpDerivative432

/-! Exact source body ActualOldCompactPositiveAngleDerivative432 -/

/-! True positive but nonantipodal physical compact angle:
directional derivative of squared principal angle is twice
the original Lie log dot the same left physical strike. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldFrameExpGroupZero432:actualFrameExpGroup 0=(1:SU2):=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup 0)=(1:Mat2)
  rw [actualFrameExpGroupMatrix,actualFrameExpAtZero432]

theorem actualOldCompactPositiveAngleDerivative432(u:SU2)(X:Fin 3→ℝ)
    (hθ:0<angle u)(hu:chord u<2):
    HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
      (2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c) 0:=by
  let f:=fun t:ℝ=>(fundamental (actualFrameExpGroup (t • X)*u) 0 0).re
  have hf:HasDerivAt f (-∑c:Fin 3,X c*actualOldCompactVector432 u c) 0:=
    actualOldCompactScalarLeftExpDerivative432 u X
  have hf0:f 0=(fundamental u 0 0).re:=by simp [f,actualOldFrameExpGroupZero432]
  have hθπ:angle u<Real.pi:=angleLtPi u hu
  have h1:f 0≠-1:=by
    intro hh
    have h:=hθπ
    unfold angle at h
    rw [←hf0,hh,Real.arccos_neg_one] at h
    exact (lt_irrefl _ h)
  have h2:f 0≠1:=by
    intro hh
    have h:=hθ
    unfold angle at h
    rw [←hf0,hh,Real.arccos_one] at h
    exact (lt_irrefl _ h)
  have hs0:0<Real.sin (angle u):=Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have hs:Real.sqrt (1-(f 0)^2)=Real.sin (angle u):=by
    rw [hf0,←nativeAngleCos u]
    have he:1-(Real.cos (angle u))^2=(Real.sin (angle u))^2:=by nlinarith [Real.sin_sq_add_cos_sq (angle u)]
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hs0]
  have hh:=((Real.hasDerivAt_arccos h1 h2).comp 0 hf).pow 2
  have he:
      (fun t:ℝ=>(Real.arccos (f t))^2)=
        (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2):=rfl
  change HasDerivAt (fun t:ℝ=>(Real.arccos (f t))^2) _ 0 at hh
  rw [he] at hh
  have hval:Real.arccos (f 0)=angle u:=by rw [hf0];rfl
  change HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
    (2*(Real.arccos (f 0))^(2-1)*(-(1/Real.sqrt (1-(f 0)^2))*(-∑c:Fin 3,X c*actualOldCompactVector432 u c))) 0 at hh
  rw [hval,hs] at hh
  have hd:2*(angle u)^(2-1)*(-(1/Real.sin (angle u))*(-∑c:Fin 3,X c*actualOldCompactVector432 u c))=
      2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c:=by
    norm_num [actualOldCompactLogVector432,actualOldCompactVector432]
    simp only [←mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    ring
  simpa only [←mul_assoc,hd] using hh
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactPositiveAngleDerivative432

/-! Exact source body ActualOldCompactZeroAngleDerivative432 -/

/-! True identity endpoint is not a singular angle squared
derivative: principal angle squared of actual Exp(tX) equals
t² times physical direction squared near zero. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldCompactAngleExp432(v:Fin 3→ℝ)
    (h:Real.sqrt (∑c,v c^2)≤Real.pi):
    angle (actualFrameExpGroup v)=Real.sqrt (∑c,v c^2):=by
  let s:=∑c,v c^2
  have hs:0≤s:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  unfold angle
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  change Real.arccos ((quat (actualFrameCosSeries s) _ _ _) 0 0).re=Real.sqrt s
  have he:((quat (actualFrameCosSeries s) (actualFrameSincSeries s*v 2)
      (actualFrameSincSeries s*v 1) (actualFrameSincSeries s*v 0)) 0 0).re=actualFrameCosSeries s:=by
    simp [quat,Complex.add_re,Complex.mul_re]
  rw [he,←Real.sq_sqrt hs,actualFrameCosSquareEval,Real.arccos_cos (Real.sqrt_nonneg _) h]
  rw [Real.sq_sqrt hs]

theorem actualOldCompactZeroAngleDerivative432(u:SU2)(X:Fin 3→ℝ)
    (hθ:angle u=0)(hu:chord u<2):
    HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
      (2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c) 0:=by
  have hz:actualOldCompactLogVector432 u=0:=by funext c; simp [actualOldCompactLogVector432,hθ]
  have he:=actualOldCompactLogExp432 u hu
  rw [hz,actualOldFrameExpGroupZero432] at he
  rw [←he]
  simp only [mul_one]
  have hval:2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c=0:=by simp [hz]
  have hz1:actualOldCompactLogVector432 (1:SU2)=0:=by rw [he];exact hz
  rw [hz1]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  let s:=∑c:Fin 3,X c^2
  let r:=Real.sqrt s
  have hs:0≤s:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hr:0≤r:=Real.sqrt_nonneg _
  have hslope:∀t:ℝ,∑c:Fin 3,(t • X) c^2=t^2*s:=by
    intro t
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,s,Finset.mul_sum]
  have hroot:∀t:ℝ,Real.sqrt (∑c:Fin 3,(t • X) c^2)=|t| * r:=by
    intro t
    rw [hslope,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq_eq_abs]
  have hc:ContinuousAt (fun t:ℝ=>|t| * r) 0:=(continuous_abs.mul continuous_const).continuousAt
  have ht:∀ᶠ t:ℝ in nhds 0, |t| * r<Real.pi:=by
    apply hc.eventually_lt continuousAt_const
    simp [Real.pi_pos]
  have hfun:(fun t:ℝ=>angle (actualFrameExpGroup (t • X))^2)=ᶠ[nhds 0]
      (fun t:ℝ=>t^2*s):=by
    filter_upwards [ht] with t ht
    have hh:=actualOldCompactAngleExp432 (t • X) (by rw [hroot]; exact ht.le)
    rw [hh,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _)),hslope]
  have hd:HasDerivAt (fun t:ℝ=>t^2*s) 0 0:=by
    simpa using ((hasDerivAt_id 0).pow 2).mul_const s
  exact hd.congr_of_eventuallyEq hfun

theorem actualOldCompactAngleSquareDerivative432(u:SU2)(X:Fin 3→ℝ)
    (hu:chord u<2):
    HasDerivAt (fun t:ℝ=>angle (actualFrameExpGroup (t • X)*u)^2)
      (2*∑c:Fin 3,X c*actualOldCompactLogVector432 u c) 0:=by
  by_cases h:angle u=0
  · exact actualOldCompactZeroAngleDerivative432 u X h hu
  · exact actualOldCompactPositiveAngleDerivative432 u X
      (lt_of_le_of_ne (Real.arccos_nonneg _) (Ne.symm h)) hu
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactAngleSquareDerivative432

/-! Exact source body ActualOldCompactMeanAngleZero432 -/

/-! Literal actual common-left angle minimizer has exact
mean-zero actual Lie logarithms. Identity angle derivative is
included, no division by vanishing sin in this step. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactMeanAngleZero432(h:I→SU2)(c:SU2)
    (hmin:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q)
    (hsmall:∀i,chord (c*h i)<2)(k:Fin 3):
    ∑i:I,actualOldCompactLogVector432 (c*h i) k=0:=by
  let X:Fin 3→ℝ:=Pi.single k 1
  let f:ℝ→ℝ:=fun t=>actualOldCompactMeanAngleCost432 h (actualFrameExpGroup (t • X)*c)
  have hloc:IsLocalMin f 0:=Filter.Eventually.of_forall (fun t=>by
    have hf0:f 0=actualOldCompactMeanAngleCost432 h c:=by simp [f,actualOldFrameExpGroupZero432]
    rw [hf0]
    exact hmin _)
  have hline:HasDerivAt f (∑i:I,2*∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a) 0:=by
    have hsum:HasDerivAt (fun t:ℝ=>∑i:I,angle (actualFrameExpGroup (t • X)*(c*h i))^2)
        (∑i:I,2*∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a) 0:=by
      apply HasDerivAt.fun_sum
      intro i _
      exact actualOldCompactAngleSquareDerivative432 (c*h i) X (hsmall i)
    have he:(fun t:ℝ=>∑i:I,angle (actualFrameExpGroup (t • X)*(c*h i))^2)=f:=by
      funext t
      unfold f actualOldCompactMeanAngleCost432
      simp [mul_assoc]
    rwa [he] at hsum
  have hzero: (∑i:I,2*∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a)=0:=
    hline.deriv.symm.trans hloc.deriv_eq_zero
  have he:∀i:I,∑a:Fin 3,X a*actualOldCompactLogVector432 (c*h i) a=
       actualOldCompactLogVector432 (c*h i) k:=by
    intro i
    rw [Finset.sum_eq_single k]
    · simp [X]
    · intro a _ ha
      simp [X,Pi.single_eq_of_ne ha]
    · simp
  simp_rw [he,←Finset.mul_sum] at hzero
  linarith
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactMeanAngleZero432

/-! Exact source body ActualOldCompactFrameAnalyticCost432 -/

/-! Literal original compact ordered physical totalCost equals
the actual analytic frameObjective on the genuine exp coordinates
with exact 1/(2|I|²) factor. No distinct objective fitted. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section

theorem actualOldFrameExpGroupNegInv432(v:Fin 3→ℝ):
    actualFrameExpGroup (fun c=>-v c)=(actualFrameExpGroup v)⁻¹:=by
  apply XuGap.ActualSU2HaarU01.mat_injective
  change fundamental (actualFrameExpGroup (fun c=>-v c))=fundamental ((actualFrameExpGroup v)⁻¹)
  rw [fund_inv,actualFrameExpGroupMatrix,actualFrameExpGroupMatrix,actualFrameExpQuat,actualFrameExpQuat]
  have hs:(∑a:Fin 3,(-v a)^2)=∑a:Fin 3,v a^2:=by simp
  rw [hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [quat,Matrix.star_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im] <;> ring

variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
theorem actualOldOrderedCompactAnalyticCost432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I):
    actualFrameObjective U (actualOrderedFrameTable r lift σ) 0 z=
      ((Fintype.card I:ℝ)^2)⁻¹*(1/2:ℝ)*
        totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
          (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c))):=by
  unfold actualFrameObjective totalCost pairCost
  rw [mul_assoc]
  apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro o _
  let W:=actualOrderedFrameTable r lift σ
  let g:=actualFrameFullPairGroup432 U W 0 z i j o
  have hg:g=actualFrameExpGroup (fun c=>z (i,c))*
      actualOldOrderedCompactBasedPair432 U W i j o*(actualFrameExpGroup (fun c=>z (j,c)))⁻¹:=by
    unfold g actualFrameFullPairGroup432 actualOldOrderedCompactBasedPair432
    rw [actualOldFrameExpGroupNegInv432]
  have hmatrix:fundamental g=actualFrameExp (fun c=>z (i,c))*actualFramePairMatrix U W 0 i j o*
      actualFrameExp (fun c=>-z (j,c)):=actualFrameFullPairGroupRead432 U W 0 z i j o
  change (1/24:ℝ)*(1-(1/2:ℝ)*traceReal (actualFrameExp (fun c=>z (i,c))*
      actualFramePairMatrix U W 0 i j o*actualFrameExp (fun c=>-z (j,c))))=
      (1/2:ℝ)*((1/24:ℝ)*chord (actualFrameExpGroup (fun c=>z (i,c))*
        actualOldOrderedCompactBasedPair432 U W i j o*(actualFrameExpGroup (fun c=>z (j,c)))⁻¹)^2)
  rw [←hmatrix,←hg]
  have hch:=chord_sq g
  have ht:=traceReal_eq g
  rw [ht]
  nlinarith [hch]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedCompactAnalyticCost432

/-! Exact source body ActualOldCompactMinStationaryFromLogs432 -/

/-! Genuine actual original compact minimizing field written
in actual mean-zero log coordinates gives the actual completed
stationarity equation. No abstract stationary fit. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactMinStationaryFromLogs432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (hmin:∀h:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
      totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
      (fun _=>1/24) h)
    (hzero:∀c:Fin 3,∑i:I,z (i,c)=0):
    actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOrderedFrameTable r lift σ
  have hreal:∀z':FrameVec I,actualFrameObjective U W 0 z≤actualFrameObjective U W 0 z':=by
    intro z'
    rw [actualOldOrderedCompactAnalyticCost432,actualOldOrderedCompactAnalyticCost432]
    exact mul_le_mul_of_nonneg_left (hmin _) (by positivity)
  have hloc:IsLocalMin (fun z'=>actualFrameObjective U W 0 z') z:=
    Filter.Eventually.of_forall hreal
  have hg:=hloc.fderiv_eq_zero
  have hg0:actualFrameGradient U W 0 z=0:=by
    funext p
    simp [actualFrameGradient,hg]
  have hm:frameMeanMatrix *ᵥ z=0:=by
    funext p
    simp [actualOldFrameMeanMatrixRead432,hzero]
  have hp:frameP *ᵥ z=z:=by
    rw [frameP_eq,Matrix.sub_mulVec,Matrix.one_mulVec,hm,sub_zero]
  unfold actualFrameY
  rw [hp,hg0,Matrix.mulVec_zero,smul_zero,Matrix.sub_mulVec,Matrix.one_mulVec,hp,sub_self,add_zero]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactMinStationaryFromLogs432

/-! Exact source body ActualOldCompactWeakStationaryExists432 -/

/-! Literal original old protected weak branch population:
complete based pair weak bound and strict local delay give
an actual mean-zero log global compact minimizer and actual Y=0.
No independently chosen stationary chart, no global weak law. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldCompactCostCommonLeft432 {J:Type}[Fintype J]
    (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(c:SU2):
    totalCost W w (fun i=>c*h i)=totalCost W w h:=by
  have hW:actualOldPairGauge432 (fun _=>1) W=W:=by
    funext i j o
    simp [actualOldPairGauge432]
  have hh:actualOldFrameGauge432 (fun _=>1) c h=(fun i=>c*h i):=by
    funext i
    simp [actualOldFrameGauge432]
  have hp:=actualOldTotalCostGauge432 (fun _=>1) c W w h
  rw [hW,hh] at hp
  exact hp

theorem actualOldCompactChordLtTwoFromAngle432(u:SU2)(h:angle u<Real.pi):
    chord u<2:=by
  have ha:-1<(fundamental u 0 0).re:=Real.arccos_lt_pi.mp h
  have hs:=chord_sq u
  have hc0:0≤chord u:=Real.sqrt_nonneg _
  apply (sq_lt_sq₀ hc0 (by norm_num : 0≤(2:ℝ))).mp
  nlinarith

def actualOldCompactWeakLogBound432(I:Type)[Fintype I](ε:ℝ):ℝ:=
  Real.sqrt (Fintype.card I:ℝ)*((Real.pi/2)*(Real.sqrt ((Fintype.card I:ℝ)^2*Fintype.card FrameOrder)+1)*ε)

variable {n:ℕ}[NeZero n]
theorem actualOldCompactWeakStationaryExists432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)(r0:I):
    ∃z:FrameVec I,
      (∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)∧
      (∀c:Fin 3,∑i:I,z (i,c)=0)∧
      (∀h:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
        totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) h)∧
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  obtain ⟨h,hmin⟩:=actualOldCompactFrameMinExists432 W (fun _=>1/24)
  obtain ⟨c,hangle,hbound⟩:=actualOldOrderedCompactMeanAngleMin432 U r lift σ h ε hε hW hmin r0
  let f:=fun i:I=>c*((h r0)⁻¹*h i)
  have hfangle:∀i,angle (f i)≤actualOldCompactWeakLogBound432 I ε:=hbound
  have hfsmall:∀i,chord (f i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hfangle i).trans_lt hsmall)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (f p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=f i:=fun i=>
    actualOldCompactLogExp432 (f i) (hfsmall i)
  have hz:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>
    actualOldCompactMeanAngleZero432 (fun i=>(h r0)⁻¹*h i) c hangle hfsmall d
  have hcost:totalCost W (fun _=>1/24) f=totalCost W (fun _=>1/24) h:=by
    dsimp [f]
    rw [←actualOldCompactCostCommonLeft432 W (fun _=>1/24) h (c*(h r0)⁻¹)]
    congr 1
    funext i
    rw [mul_assoc]
  have hzmin:∀h':I→SU2,totalCost W (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost W (fun _=>1/24) h':=by
    intro h'
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=f from funext hexp,hcost]
    exact hmin h'
  refine ⟨z,fun p=>(actualOldCompactLogCoordLeAngle432 (f p.1) (hfsmall p.1) p.2).trans (hfangle p.1),
    hz,hzmin,?_⟩
  exact actualOldCompactMinStationaryFromLogs432 U r lift σ z hzmin hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactWeakStationaryExists432

/-! Exact source body ActualOldCompactWeakStationaryFromGivenMin432 -/

/-! Actual given original compact minimizing branch has small
mean-zero representation in its SAME common-left orbit.
Rooted raw frame data are unchanged, no independent min fit. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
theorem actualOldCompactWeakStationaryFromGivenMin432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)(r0:I)
    (h:I→SU2)
    (hmin:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) q):
    ∃c:SU2,∃z:FrameVec I,
      (∀i,actualFrameExpGroup (fun d=>z (i,d))=c*((h r0)⁻¹*h i))∧
      (∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)∧
      (∀c:Fin 3,∑i:I,z (i,c)=0)∧
      (∀h:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) (fun i=>actualFrameExpGroup (fun c=>z (i,c)))≤
        totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
        (fun _=>1/24) h)∧
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  obtain ⟨c,hangle,hbound⟩:=actualOldOrderedCompactMeanAngleMin432 U r lift σ h ε hε hW hmin r0
  let f:=fun i:I=>c*((h r0)⁻¹*h i)
  have hfangle:∀i,angle (f i)≤actualOldCompactWeakLogBound432 I ε:=hbound
  have hfsmall:∀i,chord (f i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hfangle i).trans_lt hsmall)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (f p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=f i:=fun i=>
    actualOldCompactLogExp432 (f i) (hfsmall i)
  have hz:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>
    actualOldCompactMeanAngleZero432 (fun i=>(h r0)⁻¹*h i) c hangle hfsmall d
  have hcost:totalCost W (fun _=>1/24) f=totalCost W (fun _=>1/24) h:=by
    dsimp [f]
    rw [←actualOldCompactCostCommonLeft432 W (fun _=>1/24) h (c*(h r0)⁻¹)]
    congr 1
    funext i
    rw [mul_assoc]
  have hzmin:∀h':I→SU2,totalCost W (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost W (fun _=>1/24) h':=by
    intro h'
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=f from funext hexp,hcost]
    exact hmin h'
  refine ⟨c,z,hexp,fun p=>(actualOldCompactLogCoordLeAngle432 (f p.1) (hfsmall p.1) p.2).trans (hfangle p.1),
    hz,hzmin,?_⟩
  exact actualOldCompactMinStationaryFromLogs432 U r lift σ z hzmin hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactWeakStationaryFromGivenMin432

