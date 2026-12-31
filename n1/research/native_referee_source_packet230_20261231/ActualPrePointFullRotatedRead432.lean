import ActualPrePointFrameTransport432
import ActualPrePointGlobalChartRead432

/-! Actual legal compact local-chart read from the physical
strict-time compact reads and exact same-W smeared rotation.
Full COMPLEX profiles, not only normalized nonnegative bumps.
Rotation is a genuine measure-preserving coordinate map, not
a second regulator or independently transformed expectation. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Matrix Complex MeasureTheory Filter
open TargetReconstruction.Periodic.Chain
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem directionTest_support (n : UnitDirection) (g : Test) :
    tsupport (directionTest n g)=
      (directionMoveEquiv n).symm ⁻¹' tsupport g := by
  change tsupport (g ∘ (directionMoveEquiv n).symm.toHomeomorph)=_
  exact tsupport_comp_eq_preimage g (directionMoveEquiv n).symm.toHomeomorph

theorem actualRotatedWordDisjoined (o : Ops V) {k : ℕ}
    (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test)
    (hw : Disjoined (word v g)) :
    Disjoined (word (fun i=>o.rot (directionSpin n,1) (v i))
      (fun i=>directionTest n (g i))) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    exact directionTest_compact n _ (hw.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    have hd := (List.pairwise_ofFn.mp hw.2) hij
    rw [directionTest_support,directionTest_support]
    exact Set.disjoint_left.2 fun x hx hy=>Set.disjoint_left.mp hd hx hy

theorem actualFullRotatedCompactReads (o : Ops V) (K : Points V) (W : Word V→ℂ)
    (cov : ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test),
      Disjoined (word v g)→
      W (word (fun i=>o.rot (directionSpin n,1) (v i))
        (fun i=>directionTest n (g i)))=W (word v g))
    (strictRead : ∀ k (v : Fin k→V) (g : Fin k→Test),
      Disjoined (word v g)→
      (∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→strictTime x)→
      W (word v g)=∫ x : Fin k→Space,(∏ i,g i (x i))*K k x v) :
    ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Test),
      Disjoined (word v g)→
      (∀ x : Fin k→Space,(∀ i,x i∈tsupport (g i))→
        strictTime (directionChart n x))→
      W (word v g)=∫ x : Fin k→Space,(∏ i,g i (x i))*actualLocalKernel o K n x v := by
  intro k n v g hw hchart
  let e := directionTuple k n
  let vr (i : Fin k) := o.rot (directionSpin n,1) (v i)
  let gr (i : Fin k) := directionTest n (g i)
  have hdis : Disjoined (word vr gr) := actualRotatedWordDisjoined o n v g hw
  have htime (y : Fin k→Space) (hy : ∀ i,y i∈tsupport (gr i)) : strictTime y := by
    have hh (i : Fin k) : (e.symm y) i∈tsupport (g i) := by
      have h := hy i
      change y i∈tsupport (directionTest n (g i)) at h
      rw [directionTest_support] at h
      exact h
    have h := hchart (e.symm y) hh
    change strictTime (e (e.symm y)) at h
    simpa using h
  have hread := strictRead k vr gr hdis htime
  let F (y : Fin k→Space) := (∏ i,gr i (y i))*K k y vr
  have hcomp : F ∘ e=(fun y=>(∏ i,g i (y i))*actualLocalKernel o K n y v) := by
    funext y
    change (∏ i,directionTest n (g i) (directionMove n.val (y i)))*K k (directionChart n y) vr=_
    simp only [directionTest_eval]
    rfl
  have hmp : MeasurePreserving e := directionTuple_measurePreserving k n
  rw [←hcomp]
  calc
    _ = W (word vr gr) := (cov k n v g hw).symm
    _ = ∫ y,F y := hread
    _ = ∫ y,F (e y) := (hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding F).symm

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.directionTest_support
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualRotatedWordDisjoined
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualFullRotatedCompactReads
