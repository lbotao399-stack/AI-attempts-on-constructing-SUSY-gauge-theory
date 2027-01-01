import ActualOldCompactFrameCostGauge432
import ActualFramePairChordSquare432
import ActualOldOrderedFrameRouteCertificate432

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
