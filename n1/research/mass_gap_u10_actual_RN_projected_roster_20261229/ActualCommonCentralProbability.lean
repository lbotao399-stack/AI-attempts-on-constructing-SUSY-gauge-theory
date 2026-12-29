import XuGap.ActualCentralRNDensity
import Mathlib.Topology.Instances.ENNReal.Lemmas
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H)

/-- Actual central spectral PVM, before diagonalization. Only its spectral
theorem supplies p; scalar probability is constructed from true Ω below. -/
structure ActualCentralPVM : Prop where
  zero:p ∅=0
  one:p univ=1
  adjoint:∀ A,MeasurableSet A→ContinuousLinearMap.adjoint (p A)=p A
  meet:∀ A B,MeasurableSet A→MeasurableSet B→p A*p B=p (A∩B)
  union:∀ f:ℕ→Set Λ,(∀ n,MeasurableSet (f n))→
    Pairwise (fun n m=>Disjoint (f n) (f m))→
    ∀ u:H,HasSum (fun n=>p (f n) u) (p (⋃ n,f n) u)
  graph:∀ A,MeasurableSet A→GraphComm S.resolution.dense (F.fields univ) (p A)

variable (P:ActualCentralPVM (F:=F) p)

include P in
theorem actualCommonCentralMass_hasSum (f:ℕ→Set Λ) (hf:∀ n,MeasurableSet (f n))
    (hd:Pairwise (fun n m=>Disjoint (f n) (f m))) (u:H):
    HasSum (fun n=>‖p (f n) u‖^2) (‖p (⋃ n,f n) u‖^2):=by
  let v:=p (⋃ n,f n) u
  have h:HasSum (fun n=>p (f n) u) v:=P.union f hf hd u
  have hc:HasSum (fun n=>⟪v,p (f n) u⟫_ℂ) ⟪v,v⟫_ℂ:=h.mapL (innerSL ℂ v)
  have hr:HasSum (fun n=>(⟪v,p (f n) u⟫_ℂ).re) (⟪v,v⟫_ℂ).re:=hc.mapL Complex.reCLM
  have he(n:ℕ):⟪v,p (f n) u⟫_ℂ=⟪p (f n) u,p (f n) u⟫_ℂ:=by
    dsimp only [v]
    rw [←ContinuousLinearMap.adjoint_inner_right,P.adjoint _ (MeasurableSet.iUnion hf),
      ←ContinuousLinearMap.mul_apply,P.meet _ _ (MeasurableSet.iUnion hf) (hf n),
      inter_eq_right.mpr (subset_iUnion f n)]
    rw [actualCentralProjectionMatrix (p (f n)) (P.adjoint _ (hf n))]
    rw [P.meet _ _ (hf n) (hf n),inter_self]
  have hh(n:ℕ):(⟪v,p (f n) u⟫_ℂ).re=‖p (f n) u‖^2:=by
    rw [he]
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  have hv:(⟪v,v⟫_ℂ).re=‖v‖^2:=by
    exact inner_self_eq_norm_sq (𝕜:=ℂ) _
  simp_rw [hh,hv] at hr
  exact hr

/-- The scalar probability of the literal spectral center, not an input
probability on an independently chosen diagonal carrier. -/
def actualCommonCenterMeasure : Measure Λ :=
  Measure.ofMeasurable (fun A _=>ENNReal.ofReal (actualCommonCentralWeight F (p A)))
    (by simp [P.zero,actualCommonCentralWeight])
    (by
      intro f hf hd
      change ENNReal.ofReal (‖p (⋃ n,f n) F.vacuum‖^2)=
        ∑' n,ENNReal.ofReal (‖p (f n) F.vacuum‖^2)
      have h:=actualCommonCentralMass_hasSum p P f hf hd F.vacuum
      rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>sq_nonneg _) h.summable,h.tsum_eq])

theorem actualCommonCenterMeasure_apply (A:Set Λ) (hA:MeasurableSet A):
    actualCommonCenterMeasure p P A=ENNReal.ofReal (actualCommonCentralWeight F (p A)):=by
  unfold actualCommonCenterMeasure
  exact Measure.ofMeasurable_apply _ hA

theorem actualCommonCenterMeasure_probability:IsProbabilityMeasure (actualCommonCenterMeasure p P):=by
  constructor
  rw [actualCommonCenterMeasure_apply _ _ _ MeasurableSet.univ,P.one,actualCommonCentralWeight_one,ENNReal.ofReal_one]

#print axioms XuGap.actualCommonCentralMass_hasSum
#print axioms XuGap.actualCommonCenterMeasure_apply
#print axioms XuGap.actualCommonCenterMeasure_probability
end XuGap
