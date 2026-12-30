import OsCombine
import OsRealEnd

/-!
# The translation representation from the same spatial and positive-time word motion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem four : FourClaim := by
  intro L R M S h
  letI := S.normed
  letI := S.inner
  letI := S.complete
  obtain ⟨A,B,V,P,m,u,p,z,a,zp,ap,mix,b,c,vac,fixed⟩ := h
  have hp : Heat P := ⟨ContinuousLinearMap.ext zp,
      fun s t => ContinuousLinearMap.ext (ap s t), fun s => (b s).1,fun s => (b s).2.1,
      fun v => (c v).2⟩
  obtain ⟨T,r⟩ := time_evolution P hp
  refine ⟨P,combine V T,combine_translations hp r z a (fun v => (c v).1) mix,?_,fixed,?_⟩
  · intro x
    rw [combine_apply,r.fixed _ (fixed 1),vac]
  · intro x d w
    let t : ℝ≥0 := ⟨x 0,d⟩
    refine ⟨A (spatial x) (B t w),?_,?_⟩
    · rw [m.1,m.2,add_shift]
      change translate M ((spatial x : E4) + time (x 0)) w.val = _
      rw [recombine]
    · change combine V T (spatial x) (P t (vector S w)) = _
      rw [combine_spatial r,p,u]

#print axioms OsReflection.four
end OsReflection
