import ActualPrePointQuotientOps432
import ActualPrePointCompactIntegrand432

/-! Exact registration of the actual continuum quotient point
kernel in #2330 PointLimit. The raw W was established before
point construction; canonical pointsOf is compelled by all
physical profile limits, not a chosen special subsequence.
The input hstar is the exact relation on the true continuum
quotient after reflected Lie/complexification. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex Filter
open scoped Topology ContDiff BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem actualCanonicalPointLimit
    (o : Ops V) (W : Word V→ℂ) (S : ℕ→Word V→ℂ) (G : Points V)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (read : ∀ w,Disjoined w→W w=value G w)
    (point : ∀ k (x : Fin k→Space),Function.Injective x→
      ∀ v,IsPointValue W x v (G k x v))
    (smooth : ∀ k v,ContDiffOn ℝ ∞ (fun x=>G k x v) {x | Function.Injective x})
    (hnull : ∀ v,IsNull G v→v=0)
    (hstar : ∀ A B A' B' : SL2, IsConj B A'→IsConj A B'→∀ v,
      o.star (o.rot (A,B) v)=o.rot (A',B') (o.star v)) :
    PointLimit o (pointsOf W) S := by
  have hEq (k : ℕ) (x : Fin k→Space) (hx : Function.Injective x) :
      pointsOf W k x=G k x := actualPointsOfEq W G point k x hx
  refine
    { limit := ?_
      smooth := ?_
      null_rot := ?_
      star_rot := ?_ }
  · intro w hw
    have hr := actualCanonicalPointsRead W G point read w hw.disjoined
    rw [←hr]
    exact lim w hw.disjoined
  · intro k v
    apply (smooth k v).congr
    intro x hx
    exact congrArg (fun M : MultilinearMap ℂ (fun _ : Fin k=>V) ℂ=>M v) (hEq k x hx)
  · intro g v h
    have hv : IsNull G v := by
      intro k i w x hx
      rw [←hEq k x hx]
      exact h k i w x hx
    rw [hnull v hv,map_zero]
    exact actualNullZero _
  · intro A B A' B' hc hd v
    rw [hstar A B A' B' hc hd v,sub_self]
    exact actualNullZero _

/-- The actual same selected integral and off-diagonal
smoothness themselves pay the canonical PointLimit limit.
No assumed profile integrability or point-value clause. -/
theorem actualCanonicalPointLimitFromSelectedIntegral
    (o : Ops V) (W : Word V→ℂ) (S : ℕ→Word V→ℂ) (G : Points V)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (read : ∀ w,Disjoined w→W w=value G w)
    (smooth : ∀ k v,ContDiffOn ℝ ∞ (fun x=>G k x v) {x | Function.Injective x})
    (hnull : ∀ v,IsNull G v→v=0)
    (hstar : ∀ A B A' B' : SL2, IsConj B A'→IsConj A B'→∀ v,
      o.star (o.rot (A,B) v)=o.rot (A',B') (o.star v)) :
    PointLimit o (pointsOf W) S :=
  actualCanonicalPointLimit o W S G lim read
    (fun k x hx v=>actualPointValueFromSelectedIntegral W G read smooth x hx v)
    smooth hnull hstar


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCanonicalPointLimit

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualCanonicalPointLimitFromSelectedIntegral
