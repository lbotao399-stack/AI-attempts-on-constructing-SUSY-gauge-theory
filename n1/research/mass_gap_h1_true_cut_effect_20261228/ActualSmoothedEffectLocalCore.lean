import XuGap.ActualGraphEffectOrbit
import XuGap.ActualSmoothedOperator
import XuGap.GraphAlgebra
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (D : Submodule ℂ H) (F G : Module.End ℂ D)
omit [CompleteSpace H] in
theorem actualL2Graph_to_raw (u : GraphSpace H)
    (hu : u ∈ actualFieldGraphSpace D F) :
    (u.fst,u.snd) ∈ fieldGraph F := by
  let E := WithLp.equiv 2 (H×H)
  have hc : IsClosed (E ⁻¹' (fieldGraph F : Set (H×H))) := (fieldGraph_closed F).preimage (WithLp.prod_continuous_equiv 2 H H)
  apply closure_minimal _ hc hu
  rintro v ⟨x,rfl⟩
  exact fieldGraph_mem F x

omit [CompleteSpace H] in
theorem actualRawGraph_to_L2 (u : H×H) (hu : u ∈ fieldGraph F) :
    graphPair u.1 u.2 ∈ actualFieldGraphSpace D F := by
  let E := WithLp.equiv 2 (H×H)
  have hc : IsClosed (E.symm ⁻¹' (actualFieldGraphSpace D F : Set (GraphSpace H))) :=
    isClosed_closure.preimage (WithLp.prod_continuous_equiv_symm 2 H H)
  apply closure_minimal _ hc hu
  rintro v ⟨x,rfl⟩
  exact actualFieldGraphSpace_pair D F x

omit [CompleteSpace H] in
theorem actualGraph_stable_of_preserves (hd : Dense (D:Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (R : H →L[ℂ] H) (hr : PreservesGraph R F) :
    (actualFieldGraph D F G hd h).Stable R R := by
  intro x y hxy
  have ha := actualL2Graph_to_raw D F (graphPair x y) hxy
  have hb := hr ha
  exact actualRawGraph_to_L2 D F (R x,R y) hb

theorem actualEffect_generated (hd : Dense (D:Set H))
    (h : ∀ x y : D, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (t : ℝ) (R : H →L[ℂ] H)
    (hR : PreservesGraph R F) (hR' : PreservesGraph (ContinuousLinearMap.adjoint R) F) :
    Commute R ((actualFieldGraph D F G hd h).effect t) := by
  let Q := actualFieldGraph D F G hd h
  have h1 := actualGraph_stable_of_preserves D F G hd h R hR
  have h2 := actualGraph_stable_of_preserves D F G hd h (ContinuousLinearMap.adjoint R) hR'
  apply ContinuousLinearMap.ext
  intro x
  exact (Q.local_blocks t h1 h2 x).1.symm

variable (S : JointSpectrum H)
def actualShiftedFieldRoster (f : TimeTest) (F' : ℝ → Module.End ℂ S.resolution.smooth) :
    Set (Module.End ℂ S.resolution.smooth) := {Z | ∃ q : ℝ, f q ≠ 0 ∧ Z=F' q}

theorem actualSmoothedEffect_localCore (r t : ℝ) (hr : 0 < r)
    (f : TimeTest) (F G : Module.End ℂ S.resolution.smooth)
    (F' G' : ℝ → Module.End ℂ S.resolution.smooth)
    (h : ∀ x y : S.resolution.smooth, ⟪(F x:H),(y:H)⟫_ℂ=⟪(x:H),(G y:H)⟫_ℂ)
    (h' : ∀ q, f q ≠ 0 → ∀ x y : S.resolution.smooth,
      ⟪(F' q x:H),(y:H)⟫_ℂ=⟪(x:H),(G' q y:H)⟫_ℂ)
    (hforward : ∀ q, f q ≠0 → ∀ x : S.resolution.smooth,
      (F' q (S.translate ((q*r) • axis 0) x):H)=S.move ((q*r) • axis 0) (F x:H))
    (hback : ∀ q, f q ≠0 → ∀ x : S.resolution.smooth,
      (F (S.translate (-((q*r) • axis 0)) x):H)=S.move (-((q*r) • axis 0)) (F' q x:H)) :
    LocalCore (actualShiftedFieldRoster S f F')
      (actualSmoothedOperator S r ((actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t) f hr) := by
  let E := (actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t
  let A := S.average r E f
  refine ⟨A,?_,fun x => rfl⟩
  intro R hR
  apply ContinuousLinearMap.ext
  intro x
  change R (S.average r E f x) = S.average r E f (R x)
  rw [S.average_apply,S.average_apply,← R.integral_comp_comm (S.average_int r E f x)]
  apply integral_congr_ae
  filter_upwards with q
  by_cases hq : f q = 0
  · simp [hq]
  · have hmem : F' q ∈ actualShiftedFieldRoster S f F' := ⟨q,hq,rfl⟩
    obtain ⟨h1,h2⟩ := hR (F' q) hmem
    have hc := actualEffect_generated S.resolution.smooth (F' q) (G' q) S.resolution.dense
      (h' q hq) t R h1 h2
    have he := actualGraphEffect_orbit S ((q*r) • axis 0) F G (F' q) (G' q)
      h (h' q hq) (hforward q hq) (hback q hq) t
    rw [he] at hc
    change Commute R (S.timeOrbit r E q) at hc
    rw [map_smul]
    exact congrArg (f q • ·) (DFunLike.congr_fun hc.eq x)

#print axioms XuGap.actualL2Graph_to_raw
#print axioms XuGap.actualRawGraph_to_L2
#print axioms XuGap.actualGraph_stable_of_preserves
#print axioms XuGap.actualEffect_generated
#print axioms XuGap.actualSmoothedEffect_localCore
end XuGap
