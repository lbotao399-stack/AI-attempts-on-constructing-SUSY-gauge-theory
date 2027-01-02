import ActualFirstNativeHardQ1Ultra432
import ActualOrderedLiftRouteCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
local instance : BEq Step := instBEqOfDecidableEq

def actualTreeAxesRoute432 (axes:List (Fin 4))(z:LiftVector):List Step:=
  axes.flatMap (fun i=>axisRoute i (z i))

theorem actualTreeAxisPrefixOther432 (i j:Fin 4)(h:i≠j)(z:ℤ)(k:ℕ):
    signedNet ((axisRoute i z).take k) j=0:=by
  by_cases hz:z<0 <;>
    simp [axisRoute,hz,List.take_replicate,signedNet,stepCount_replicate,h,h.symm]

theorem actualTreeAxisPrefixRestore432 (i:Fin 4)(z:ℤ)(k:ℕ):
    axisRoute i (signedNet ((axisRoute i z).take k) i)=(axisRoute i z).take k:=by
  let r:=min k z.natAbs
  by_cases hz:z<0
  · have ht:(axisRoute i z).take k=List.replicate r (.inr i):=by
      simp only [axisRoute,if_pos hz,List.take_replicate,r]
    rw [ht]
    have hn:signedNet (List.replicate r (.inr i)) i=-(r:ℤ):=by simp [signedNet,stepCount_replicate]
    rw [hn]
    by_cases hr:r=0
    · rw [hr];simp [axisRoute]
    · have hh:-(r:ℤ)<0:=by omega
      rw [axisRoute,if_pos hh,Int.natAbs_neg,Int.natAbs_natCast]
  · have ht:(axisRoute i z).take k=List.replicate r (.inl i):=by
      simp only [axisRoute,if_neg hz,List.take_replicate,r]
    rw [ht]
    have hn:signedNet (List.replicate r (.inl i)) i=(r:ℤ):=by simp [signedNet,stepCount_replicate]
    rw [hn,axisRoute,if_neg (by omega),Int.natAbs_natCast]

theorem actualTreeAxesPrefixOutside432
    (axes:List (Fin 4))(z:LiftVector)(j:Fin 4)(hj:j∉axes)(k:ℕ):
    signedNet ((actualTreeAxesRoute432 axes z).take k) j=0:=by
  induction axes generalizing k with
  | nil=>simp [actualTreeAxesRoute432,signedNet]
  | cons i axes ih=>
    have h0:j≠i:=fun h=>hj (by simp [h])
    have h1:j∉axes:=fun h=>hj (by simp [h])
    simp only [actualTreeAxesRoute432,List.flatMap_cons,List.take_append,signedNet_append]
    change signedNet ((axisRoute i (z i)).take k) j+signedNet ((actualTreeAxesRoute432 axes z).take (k-(axisRoute i (z i)).length)) j=0
    rw [actualTreeAxisPrefixOther432 i j h0.symm,ih h1]
    simp

theorem actualTreeAxesRouteCongr432 (axes:List (Fin 4))(z w:LiftVector)
    (h:∀i∈axes,z i=w i):
    actualTreeAxesRoute432 axes z=actualTreeAxesRoute432 axes w:=by
  induction axes with
  | nil=>rfl
  | cons i axes ih=>
    simp only [actualTreeAxesRoute432,List.flatMap_cons]
    rw [h i (by simp)]
    congr 1
    exact ih (fun j hj=>h j (by simp [hj]))

/-- Prefix reconstructs as the same coordinate-order route with
its exact lifted net, after replacing the original full offset
by the partial offset. This is the core tree prefix fact. -/
theorem actualTreeAxesPrefixRestore432
    (axes:List (Fin 4))(haxes:axes.Nodup)(z:LiftVector)(k:ℕ):
    actualTreeAxesRoute432 axes (fun j=>signedNet ((actualTreeAxesRoute432 axes z).take k) j)=
      (actualTreeAxesRoute432 axes z).take k:=by
  induction axes generalizing k with
  | nil=>simp [actualTreeAxesRoute432]
  | cons i axes ih=>
    have hn: i∉axes:=(List.nodup_cons.mp haxes).1
    have hd:axes.Nodup:=(List.nodup_cons.mp haxes).2
    let a:=axisRoute i (z i)
    let p:=actualTreeAxesRoute432 axes z
    have ht:(actualTreeAxesRoute432 (i::axes) z).take k=
        a.take k ++ p.take (k-a.length):=by
      simp [actualTreeAxesRoute432,a,p,List.take_append]
    rw [ht]
    simp only [actualTreeAxesRoute432,List.flatMap_cons,signedNet_append]
    have hz:signedNet (p.take (k-a.length)) i=0:=
      actualTreeAxesPrefixOutside432 axes z i hn _
    rw [hz,add_zero,actualTreeAxisPrefixRestore432]
    congr 1
    have he:actualTreeAxesRoute432 axes
      (fun j=>signedNet (a.take k) j+signedNet (p.take (k-a.length)) j)=
        actualTreeAxesRoute432 axes
          (fun j=>signedNet (p.take (k-a.length)) j):=by
      apply actualTreeAxesRouteCongr432
      intro j hj
      have hij:i≠j:=fun h=>hn (h.symm ▸ hj)
      rw [actualTreeAxisPrefixOther432 i j hij,zero_add]
    change actualTreeAxesRoute432 axes (fun j=>signedNet (a.take k) j+signedNet (p.take (k-a.length)) j)=p.take (k-a.length)
    rw [he,ih hd]

def actualTreeOrderAxes432 (σ:FrameOrder):List (Fin 4):=
  [σ 0,σ 1,σ 2,σ 3]

theorem actualTreeOrderAxesNodup432 (σ:FrameOrder):
    (actualTreeOrderAxes432 σ).Nodup:=by
  simp [actualTreeOrderAxes432,σ.injective.eq_iff]

theorem actualTreeOrderedRoute_eq432 (σ:FrameOrder)(z:LiftVector):
    actualTreeAxesRoute432 (actualTreeOrderAxes432 σ) z=actualOrderedLiftRoute σ z:=by
  simp [actualTreeAxesRoute432,actualTreeOrderAxes432,actualOrderedLiftRoute,
    List.append_assoc]

theorem actualTreeOrderedPrefixRestore432 (σ:FrameOrder)(z:LiftVector)(k:ℕ):
    actualOrderedLiftRoute σ (fun j=>signedNet ((actualOrderedLiftRoute σ z).take k) j)=
      (actualOrderedLiftRoute σ z).take k:=by
  simp_rw [←actualTreeOrderedRoute_eq432]
  exact actualTreeAxesPrefixRestore432 _ (actualTreeOrderAxesNodup432 σ) z k

theorem actualTreeAxisPrefixBound432 (i:Fin 4)(z:ℤ)(k:ℕ):
    min 0 z≤signedNet ((axisRoute i z).take k) i ∧
      signedNet ((axisRoute i z).take k) i≤max 0 z:=by
  let r:=min k z.natAbs
  have hr:(r:ℤ)≤|z|:=by rw [←Int.natCast_natAbs];exact_mod_cast Nat.min_le_right k z.natAbs
  by_cases hz:z<0
  · have ht:(axisRoute i z).take k=List.replicate r (.inr i):=by simp only [axisRoute,if_pos hz,List.take_replicate,r]
    rw [ht]
    have hn:signedNet (List.replicate r (.inr i)) i=-(r:ℤ):=by simp [signedNet,stepCount_replicate]
    rw [hn]
    rw [abs_of_neg hz] at hr
    omega
  · have ht:(axisRoute i z).take k=List.replicate r (.inl i):=by simp only [axisRoute,if_neg hz,List.take_replicate,r]
    rw [ht]
    have hn:signedNet (List.replicate r (.inl i)) i=(r:ℤ):=by simp [signedNet,stepCount_replicate]
    rw [hn]
    rw [abs_of_nonneg (by omega)] at hr
    omega

theorem actualTreeAxesPrefixBound432
    (axes:List (Fin 4))(haxes:axes.Nodup)(z:LiftVector)(j:Fin 4)(k:ℕ):
    min 0 (z j)≤signedNet ((actualTreeAxesRoute432 axes z).take k) j ∧
      signedNet ((actualTreeAxesRoute432 axes z).take k) j≤max 0 (z j):=by
  induction axes generalizing k with
  | nil=>simp [actualTreeAxesRoute432,signedNet,min_le_left,le_max_left]
  | cons i axes ih=>
    have hn:i∉axes:=(List.nodup_cons.mp haxes).1
    have hd:axes.Nodup:=(List.nodup_cons.mp haxes).2
    simp only [actualTreeAxesRoute432,List.flatMap_cons,List.take_append,signedNet_append]
    change min 0 (z j)≤signedNet ((axisRoute i (z i)).take k) j+signedNet ((actualTreeAxesRoute432 axes z).take (k-(axisRoute i (z i)).length)) j ∧
      signedNet ((axisRoute i (z i)).take k) j+signedNet ((actualTreeAxesRoute432 axes z).take (k-(axisRoute i (z i)).length)) j≤max 0 (z j)
    by_cases h:i=j
    · subst j
      rw [actualTreeAxesPrefixOutside432 axes z i hn,add_zero]
      exact actualTreeAxisPrefixBound432 i (z i) k
    · rw [actualTreeAxisPrefixOther432 i j h,zero_add]
      exact ih hd _

theorem actualTreeOrderedPrefixBound432 (σ:FrameOrder)(z:LiftVector)(j:Fin 4)(k:ℕ):
    min 0 (z j)≤signedNet ((actualOrderedLiftRoute σ z).take k) j ∧
      signedNet ((actualOrderedLiftRoute σ z).take k) j≤max 0 (z j):=by
  rw [←actualTreeOrderedRoute_eq432]
  exact actualTreeAxesPrefixBound432 _ (actualTreeOrderAxesNodup432 σ) z j k


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualTreeOrderedPrefixRestore432
#print axioms Step17Source.Occupied.HardTwo.actualTreeOrderedPrefixBound432
