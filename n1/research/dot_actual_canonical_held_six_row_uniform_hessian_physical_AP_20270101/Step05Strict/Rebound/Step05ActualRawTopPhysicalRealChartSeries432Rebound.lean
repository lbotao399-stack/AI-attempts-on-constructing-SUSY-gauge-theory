import Step05ActualRawTopFrameExpMatrixSeries432Rebound

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

def rawTopPhysicalRealFrame432(A:RawTopPhysicalPotential432 n)(w:ℝ):Config n:=
  fun e=>actualFrameExpGroup (fun a=>w*A e a)

theorem rawTopFrameStoredLieScale432(A:RawTopPhysicalPotential432 n)(w:ℝ)(e:Link n):
    actualFrameLie (fun a=>w*A e a)=(w:ℂ) • rawTopPhysicalStoredMatrix432 A e:=by
  unfold actualFrameLie rawTopPhysicalStoredMatrix432
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_smul,Complex.ofReal_mul]

theorem rawTopPhysicalRealFrameMatrix432(A:RawTopPhysicalPotential432 n)(w:ℝ)(e:Link n):
    fundamental (rawTopPhysicalRealFrame432 A w e)=
      NormedSpace.exp ((w:ℂ) • rawTopPhysicalStoredMatrix432 A e):=by
  rw [rawTopPhysicalRealFrame432,rawTopActualFrameExpGroupMatrix432,rawTopFrameStoredLieScale432]

theorem rawTopPhysicalRealFrameInvMatrix432(A:RawTopPhysicalPotential432 n)(w:ℝ)(e:Link n):
    fundamental ((rawTopPhysicalRealFrame432 A w e)⁻¹)=
      NormedSpace.exp (-((w:ℂ) • rawTopPhysicalStoredMatrix432 A e)):=by
  let X:Mat2:=(w:ℂ) • rawTopPhysicalStoredMatrix432 A e
  let g:=rawTopPhysicalRealFrame432 A w e
  have hg:fundamental g=NormedSpace.exp X:=rawTopPhysicalRealFrameMatrix432 A w e
  have hmul:fundamental g*NormedSpace.exp (-X)=1:=by
    have hx:X∈Metric.eball (0:Mat2) (NormedSpace.expSeries ℂ Mat2).radius:=by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hn:-X∈Metric.eball (0:Mat2) (NormedSpace.expSeries ℂ Mat2).radius:=by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    rw [hg,←NormedSpace.exp_add_of_commute_of_mem_ball (𝕂:=ℂ)
      (Commute.refl X).neg_right hx hn,add_neg_cancel,NormedSpace.exp_zero]
  change fundamental g⁻¹=NormedSpace.exp (-X)
  calc
    _=fundamental g⁻¹*(fundamental g*NormedSpace.exp (-X)):=by rw [hmul,mul_one]
    _=(fundamental g⁻¹*fundamental g)*NormedSpace.exp (-X):=by rw [mul_assoc]
    _=NormedSpace.exp (-X):=by rw [←fund_mul,inv_mul_cancel,fund_one,one_mul]

theorem rawTopPhysicalRealSignedStep432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(s:Step):
    fundamental (stepUnit (rawTopPhysicalRealFrame432 A w) x s)=
      NormedSpace.exp ((w:ℂ) • rawTopPhysicalSignedMatrix432 A x s):=by
  cases s with
  | inl i=>exact rawTopPhysicalRealFrameMatrix432 A w (x,i)
  | inr i=>
    rw [stepUnit,rawTopPhysicalRealFrameInvMatrix432,rawTopPhysicalSignedMatrix432,smul_neg]

/-- Exact actual compact positive/negative stored group route,
on one original raw real chart, equals the literal analytic
ordered matrix exponential path evaluated at the same w. -/
theorem rawTopPhysicalRealPathMatrix432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step):
    fundamental (signedTransport (rawTopPhysicalRealFrame432 A w) x p)=
      rawTopPhysicalPathExp432 A w x p:=by
  induction p generalizing x with
  | nil=>exact fund_one
  | cons s p ih=>
    rw [signedTransport,fund_mul,rawTopPhysicalRealSignedStep432,ih]
    rfl

theorem rawTopPhysicalRealPathHasSum432(A:RawTopPhysicalPotential432 n)(w:ℝ)
    (x:Site n)(p:List Step):
    HasSum (fun k=>(w:ℂ)^k • rawTopPhysicalPathCoeff432 A x p k)
      (fundamental (signedTransport (rawTopPhysicalRealFrame432 A w) x p)):=by
  rw [rawTopPhysicalRealPathMatrix432]
  exact rawTopPhysicalPathSeries432 A w x p

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalRealPathMatrix432
#print axioms Step17Source.Occupied.Marked.rawTopPhysicalRealPathHasSum432
