import B7ActualOldDirectReferenceDQ432

/-! Actual old copied FIELD dependence, distinct from original
input tangent dependence. On the true complete protected
frame read bank equality of copied stored fields implies
literal equality of the entire Y(a,z), its actual derivatives and
actual velocity at the same protected root. Source-only. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativePathEdit948
noncomputable section
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

theorem actualOldFramePathFieldReads432(U V:Config n)(a:ActualFrameInput n)(x:Site n)(p:List Step)
    (h:∀l∈actualRouteReads x p,U l=V l):
    actualFramePathMatrix U a x p=actualFramePathMatrix V a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualFramePathMatrix,actualRouteReads] at h ⊢
    have hs:actualFrameStepMatrix U a x s=actualFrameStepMatrix V a x s:=by
      cases s with
      | inl j=>simp [actualFrameStepMatrix,h (x,j) (by simp)]
      | inr j=>simp [actualFrameStepMatrix,h (retreat x j,j) (by simp)]
    rw [hs,ih (stepEnd x s) (fun l hl=>h l (List.mem_cons_of_mem _ hl))]

variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
variable (W:ActualFramePairRoutes n I J)

theorem actualOldFramePairFieldReads432(U V:Config n)(a:ActualFrameInput n)(x u:I)(o:J)
    (h:∀l∈actualFramePairReadLinks W x u o,U l=V l):
    actualFramePairMatrix U W a x u o=actualFramePairMatrix V W a x u o:=by
  unfold actualFramePairMatrix
  rw [actualOldFramePathFieldReads432 U V a W.root (W.preliminary x)
      (fun l hl=>h l (by simp [actualFramePairReadLinks,hl])),
    actualOldFramePathFieldReads432 U V a (W.site x) (W.pair x u o)
      (fun l hl=>h l (by simp [actualFramePairReadLinks,hl])),
    actualOldFramePathFieldReads432 U V a (endSigned W.root (W.preliminary u))
      (reverseGaugeRoute (W.preliminary u)) (fun l hl=>h l (by simp [actualFramePairReadLinks,hl]))]

theorem actualOldFrameObjectiveFieldReads432(U V:Config n)(a:ActualFrameInput n)(z:FrameVec I)
    (h:∀l∈actualFrameFullReadLinks W,U l=V l):
    actualFrameObjective U W a z=actualFrameObjective V W a z:=by
  unfold actualFrameObjective
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro o _
  rw [actualOldFramePairFieldReads432 W U V a x u o
    (fun l hl=>h l (actualFrameFullReadContains W x u o hl))]

theorem actualOldFrameYFieldReads432(U V:Config n)(a:ActualFrameInput n)(z:FrameVec I)
    (h:∀l∈actualFrameFullReadLinks W,U l=V l):
    actualFrameY U W a z=actualFrameY V W a z:=by
  have he:(fun z'=>actualFrameObjective U W a z')=(fun z'=>actualFrameObjective V W a z'):=by
    funext z'
    exact actualOldFrameObjectiveFieldReads432 W U V a z' h
  unfold actualFrameY actualFrameGradient
  rw [he]

theorem actualOldProtectedCopiedRootReadEq432(U V:Config n)(a:ActualFrameInput n)
    (z z':FrameVec I)(domain:Set (FrameVec I))
    (h:∀l∈actualFrameFullReadLinks W,U l=V l)
    (hz:z∈domain)(hz':z'∈domain)(hU:actualFrameY U W a z=0)(hV:actualFrameY V W a z'=0)
    (unique:∀u∈domain,actualFrameY U W a u=0→u=z):
    z=z':=by
  exact (unique z' hz' (by rw [actualOldFrameYFieldReads432 W U V a z' h,hV])).symm

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem actualOldReferenceFrameVelocityFieldReads432(U V:Config N.val)
    (P:ActualFramePairRoutes N.val I FrameOrder)(z:FrameVec I)(b:ActualFrameInput N.val)
    (h:∀l∈actualFrameFullReadLinks P,U l=V l):
    actualFirstReferenceFrameVelocity432 N U P z b=actualFirstReferenceFrameVelocity432 N V P z b:=by
  have hY:∀a u,actualFrameY U P a u=actualFrameY V P a u:=
    fun a u=>actualOldFrameYFieldReads432 P U V a u h
  unfold actualFirstReferenceFrameVelocity432
  have hA:actualFrameJacobian U P 0 z=actualFrameJacobian V P 0 z:=by
    unfold actualFrameJacobian
    simp_rw [hY]
  rw [hA]
  simp_rw [hY]

end
end Step17Source.Occupied.HardTwo
