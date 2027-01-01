import ActualOldOrderedCompactMinExists432
import ActualOldCompactRootAngleBound432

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
