import OriginalActualReplicaStraight851
import OriginalActualRepairClippedField851
import OriginalActualRepairedGaugeFrame851
import Mathlib.Tactic

/-! Actual Repair(2) compatible auxiliary pair on every physical
array: clipped in the genuine centered tree gauge and then undone.
The coarse reference is the actual U_* from Repair(1), supplied with
its uniform plaquette cap; the raw integration law is not replaced. -/
namespace XuGap.ActualRepairCompatiblePair851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualReplicaParent851 ActualReplicaPlaquette851 ActualReplicaStraight851
 ActualRepairClippedField851 ActualRepairedGaugeFrame851
 ActualRepairPathCompatibility851 ActualNativeCurvatureChord851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948 ActualU1GaugeAdmissionU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def fineCenter (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):Site n:=
  let f (j:Fin 4):Fin n:=⟨L*(coord y j).val,by rw [hn]; exact Nat.mul_lt_mul_of_pos_left (coord y j).isLt hL⟩
  (f 0,f 1,f 2,f 3)

omit [NeZero n] [NeZero m] in
theorem fineCenterCoord (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m)(j:Fin 4):
    (coord (fineCenter L hL hn y) j).val=L*(coord y j).val:=by
  fin_cases j <;> rfl

omit [NeZero n] in
theorem fineCenterParent (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m):
    physicalParent L (fineCenter L hL hn y)=y:=by
  apply siteCoordInjective
  intro j
  unfold physicalParent
  rw [fromNativeSiteCoord]
  unfold nativeCenteredParent
  rw [fineCenterCoord L hL hn]
  have hshift:(L-1)/2<L:=by omega
  rw [Nat.mul_add_div hL,Nat.div_eq_of_lt hshift,add_zero]

theorem fineCenterStraight (L:ℕ)(hL:0<L)(hn:n=L*m)(U:Config m)(y:Site m)(j:Fin 4):
    signedTransport (centeredReplica L U) (fineCenter L hL hn y) (List.replicate L (.inl j))=
      U (y,j):=by
  rw [actualReplicaStraight L hL hn,fineCenterParent L hL hn]

theorem fineCenterStraightEnd (L:ℕ)(hL:0<L)(hn:n=L*m)(y:Site m)(j:Fin 4):
    straightEnd (fineCenter L hL hn y) j L=fineCenter L hL hn (advance y j):=by
  apply siteCoordInjective
  intro i
  congr 1
  rw [straightEndCoord,fineCenterCoord L hL hn,coordAdvance]
  by_cases he:j=i
  · simp only [he,if_true,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod]
    rw [fineCenterCoord L hL hn]
    rw [show L*(coord y i).val+L=L*((coord y i).val+1) by ring]
    rw [show ((L*((coord y i).val+1))%n)=((L*((coord y i).val+1))%(L*m)) by rw [←hn]]
    rw [Nat.mul_mod_mul_left]
    rw [show ((1:Fin m).val)=1%m from rfl,Nat.add_mod_mod]
  · simp [he,fineCenterCoord L hL hn]

def repairedFine (L:ℕ)(Ustar:Config m)(V:Config n)(g:Site n→SU2)
    (d0:ℝ)(χ:ℝ→ℝ):Config n:=
  gaugeFrame g (clippedField (gaugeFrame (fun x=>(g x)⁻¹) V) (centeredReplica L Ustar) d0 χ)

theorem repairedFinePlaquette (L:ℕ)(hn:n=L*m)(Ustar:Config m)(V:Config n)(g:Site n→SU2)
    (η d0:ℝ)(hη:0≤η)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (hU:∀y j i,j≠i→chord (plaquetteGroup Ustar y j i)≤η)
    (x:Site n)(j i:Fin 4)(hne:j≠i):
    chord (plaquetteGroup (repairedFine L Ustar V g d0 χ) x j i)≤η+8*d0:=by
  unfold repairedFine
  rw [gaugeFramePlaquetteChord]
  apply actualRepairedPlaquetteCap _ (centeredReplica L Ustar)
  · exact clippedFieldRelative _ _ _ hd _ hχ
  · rw [centeredReplicaPlaquette L hn Ustar x j i hne]
    split
    · exact hU _ _ _ hne
    · have hz:chord (1:SU2)=0:=by
        unfold chord traceReal
        rw [show fundamental (1:SU2)=(1:Mat2) from rfl]
        norm_num [Matrix.trace,Fin.sum_univ_two]
      rw [hz]
      exact hη

theorem repairedFineStraight (L:ℕ)(hL:0<L)(hn:n=L*m)(Ustar:Config m)(V:Config n)(g:Site n→SU2)
    (d0:ℝ)(hd:0≤d0)(χ:ℝ→ℝ)(hχ:∀s,0≤χ s ∧ χ s≤1)
    (y:Site m)(j:Fin 4)
    (hRoots:∀v:Site m,g (fineCenter L hL hn v)=1):
    chord (signedTransport (repairedFine L Ustar V g d0 χ) (fineCenter L hL hn y)
      (List.replicate L (.inl j))*(Ustar (y,j))⁻¹)≤2*(L:ℝ)*d0:=by
  unfold repairedFine
  have h2:g (endSigned (fineCenter L hL hn y) (List.replicate L (.inl j)))=1:=by
    change g (straightEnd (fineCenter L hL hn y) j L)=1
    rw [fineCenterStraightEnd L hL hn]
    exact hRoots _
  rw [gaugeFrameRootRoute _ _ _ _ (hRoots y) h2]
  apply actualRepairedStraightCap _ (centeredReplica L Ustar) _ _ _ _
  · exact clippedFieldRelative _ _ _ hd _ hχ
  · exact fineCenterStraight L hL hn Ustar y j

theorem repairedFineUnchanged (L:ℕ)(Ustar:Config m)(V:Config n)(g:Site n→SU2)
    (d0:ℝ)(hd:0<d0)(hd1:d0<1)(χ:ℝ→ℝ)(hχ:∀s,s≤1→χ s=1)(l:Link n)
    (hclose:chord (gaugeFrame (fun x=>(g x)⁻¹) V l*((centeredReplica L Ustar:Config n) l)⁻¹)≤d0):
    repairedFine L Ustar V g d0 χ l=V l:=by
  unfold repairedFine
  change g l.1 * clippedField (gaugeFrame (fun x=>(g x)⁻¹) V) (centeredReplica L Ustar) d0 χ l * (g (advance l.1 l.2))⁻¹=V l
  have hlink:=clippedFieldUnchanged (gaugeFrame (fun x=>(g x)⁻¹) V)
    (centeredReplica L Ustar) d0 hd hd1 χ hχ l hclose
  rw [hlink]
  unfold gaugeFrame
  group

end
end XuGap.ActualRepairCompatiblePair851
#print axioms XuGap.ActualRepairCompatiblePair851.fineCenterParent
#print axioms XuGap.ActualRepairCompatiblePair851.repairedFinePlaquette
#print axioms XuGap.ActualRepairCompatiblePair851.repairedFineStraight
#print axioms XuGap.ActualRepairCompatiblePair851.repairedFineUnchanged

#print axioms XuGap.ActualRepairCompatiblePair851.fineCenterStraightEnd
