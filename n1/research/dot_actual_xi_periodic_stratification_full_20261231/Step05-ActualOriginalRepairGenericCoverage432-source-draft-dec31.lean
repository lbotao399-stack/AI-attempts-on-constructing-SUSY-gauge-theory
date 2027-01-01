import Step05ActualOriginalRepairRectCuts432
import Mathlib.Tactic

/-! Closure coverage of the original integer endpoint cut pass.
Direct rational perturbation: only move integer active coordinates
by one half toward the interior. This preserves the closed integral
interval membership needed after choosing the least original rank.
No density topology or alternate cut roster. -/
namespace XuGap.ActualRepairRectCuts432
noncomputable section

/-- A half-integer cannot be an integer, proved by integer
arithmetic via doubling, avoiding any approximation. -/
theorem intCast_add_half_ne432 (a b:ℤ): ((a:ℚ)+1/2)≠(b:ℚ):=by
  intro h
  have hh:((2*a+1:ℤ):ℚ)=((2*b:ℤ):ℚ):=by
    push_cast
    linarith
  have he:2*a+1=2*b:=by exact_mod_cast hh
  omega

theorem intCast_sub_half_ne432 (a b:ℤ): ((a:ℚ)-1/2)≠(b:ℚ):=by
  intro h
  have hh:((2*a-1:ℤ):ℚ)=((2*b:ℤ):ℚ):=by
    push_cast
    linarith
  have he:2*a-1=2*b:=by exact_mod_cast hh
  omega

/-- Move inside one integral interval without crossing any integer
strictly between the old point and its perturbation. The last two
implications are direction-sensitive and imply closure coverage for
ANY original integer-endpoint piece containing the new point. -/
theorem integralIntervalGeneric432 (a b:ℤ)(x:ℚ)
    (hab:a<b)(hax:(a:ℚ)≤x)(hxb:x≤(b:ℚ)):
    ∃y:ℚ, (a:ℚ)<y ∧ y<(b:ℚ) ∧
      (∀c:ℤ,y≠(c:ℚ)) ∧
      (∀c:ℤ,(c:ℚ)≤y→(c:ℚ)≤x) ∧
      (∀c:ℤ,y≤(c:ℚ)→x≤(c:ℚ)):=by
  classical
  by_cases hi:∃c:ℤ,x=(c:ℚ)
  · obtain ⟨c,rfl⟩:=hi
    have hac:a≤c:=by exact_mod_cast hax
    have hcb:c≤b:=by exact_mod_cast hxb
    by_cases hep:c=b
    · subst c
      refine ⟨(b:ℚ)-1/2,?_,by linarith,
        intCast_sub_half_ne432 b,?_,?_⟩
      · have hb:a+1≤b:=by omega
        have hbq:((a:ℚ)+1)≤(b:ℚ):=by exact_mod_cast hb
        linarith
      · intro z hz;linarith
      · intro z hz
        by_contra! h
        have hInt:z<b:=by exact_mod_cast h
        have hStep:z+1≤b:=by omega
        have hQ:(z:ℚ)+1≤(b:ℚ):=by exact_mod_cast hStep
        linarith
    · have hlt:c<b:=lt_of_le_of_ne hcb hep
      refine ⟨(c:ℚ)+1/2,?_,?_,intCast_add_half_ne432 c,?_,?_⟩
      · linarith
      · have hc:c+1≤b:=by omega
        have hcq:(c:ℚ)+1≤(b:ℚ):=by exact_mod_cast hc
        linarith
      · intro z hz
        by_contra! h
        have hInt:c<z:=by exact_mod_cast h
        have hStep:c+1≤z:=by omega
        have hQ:(c:ℚ)+1≤(z:ℚ):=by exact_mod_cast hStep
        linarith
      · intro z hz;linarith
  · refine ⟨x,lt_of_le_of_ne hax (fun e=>hi ⟨a,e.symm⟩),
      lt_of_le_of_ne hxb (fun e=>hi ⟨b,e⟩),?_,?_,?_⟩
    · intro z h;exact hi ⟨z,h⟩
    · intro z h;exact h
    · intro z h;exact h

def strongGeneric432 (P:Rect)(y:Fin 4→ℚ):Prop:=
  relInterior P y ∧
  ∀j,j∈active P→∀z:ℤ,y j≠(z:ℚ)

theorem actualGenericPerturbation432 (P:Rect)(x:Fin 4→ℚ)
    (hx:contains P x):
    ∃y, strongGeneric432 P y ∧
      ∀Q:Rect,contains Q y→contains Q x:=by
  classical
  have hcoordinate:∀j:Fin 4,∃z:ℚ,
      (if P.lo j=P.hi j then z=(P.lo j:ℚ)
        else (P.lo j:ℚ)<z ∧ z<(P.hi j:ℚ)) ∧
      (P.lo j<P.hi j→∀c:ℤ,z≠(c:ℚ)) ∧
      (∀c:ℤ,(c:ℚ)≤z→(c:ℚ)≤x j) ∧
      (∀c:ℤ,z≤(c:ℚ)→x j≤(c:ℚ)):=by
    intro j
    by_cases he:P.lo j=P.hi j
    · have hxx:x j=(P.lo j:ℚ):=le_antisymm
        (by simpa [he] using (hx j).2) (hx j).1
      refine ⟨x j,?_,?_,?_,?_⟩
      · simp [he,hxx]
      · simp [he]
      · intro c h;exact h
      · intro c h;exact h
    · have hp:P.lo j<P.hi j:=lt_of_le_of_ne (P.ordered j) he
      obtain ⟨z,hl,hu,hn,hL,hU⟩:=integralIntervalGeneric432
        (P.lo j) (P.hi j) (x j) hp (hx j).1 (hx j).2
      exact ⟨z,by simp [he,hl,hu],fun _=>hn,hL,hU⟩
  choose y hy using hcoordinate
  refine ⟨y,⟨fun j=>(hy j).1,?_⟩,?_⟩
  · intro j hj
    exact (hy j).2.1 (by simpa [active] using hj)
  · intro Q hQ j
    exact ⟨(hy j).2.2.1 _ (hQ j).1,(hy j).2.2.2 _ (hQ j).2⟩

/-- Strong generic point of P lying in Q forces each active P
coordinate active in Q. Equal dimensions force a common plane
and strong genericity in the competing parent. -/
theorem equalDimStrongGenericOther432 (P Q:Rect)(y:Fin 4→ℚ)
    (hP:strongGeneric432 P y)(hQ:contains Q y)(hd:dim P=dim Q):
    strongGeneric432 Q y:=by
  classical
  have hSub:active P⊆active Q:=by
    intro j hj
    by_contra h
    have he:Q.lo j=Q.hi j:=by
      have hnot:¬Q.lo j<Q.hi j:=by simpa [active] using h
      exact le_antisymm (Q.ordered j) (le_of_not_gt hnot)
    have hyEq:y j=(Q.lo j:ℚ):=le_antisymm
      (by simpa [he] using (hQ j).2) (hQ j).1
    exact hP.2 j hj _ hyEq
  have hEq:active P=active Q:=Finset.eq_of_subset_of_card_le hSub
    (by simpa [dim] using hd.ge)
  have hn:∀j,j∈active Q→∀z:ℤ,y j≠(z:ℚ):=by
    intro j hj;exact hP.2 j (by rwa [hEq])
  refine ⟨?_,hn⟩
  intro j
  by_cases he:Q.lo j=Q.hi j
  · rw [if_pos he]
    exact le_antisymm (by simpa [he] using (hQ j).2) (hQ j).1
  · rw [if_neg he]
    have hj:j∈active Q:=by simp [active,lt_of_le_of_ne (Q.ordered j) he]
    exact ⟨lt_of_le_of_ne (hQ j).1 (Ne.symm (hn j hj _)),
      lt_of_le_of_ne (hQ j).2 (hn j hj _)⟩

/-- Original same-dim descending pass covers every parent closure.
Pick the least exact rank among parents containing a perturbation,
then the actual consecutive-cut piece of that parent. Integer
endpoints force the original (possibly nongeneric) point back to
the piece closure. No uniqueness or injectivity premise is needed
for this existence statement. -/
theorem actualRetainedPassCoversContained432 (parents:Finset Rect)(rank:Rect→ℕ)
    (k:ℕ)(hd:∀P∈parents,dim P=k)
    (P:Rect)(hP:P∈parents)(x:Fin 4→ℚ)(hx:contains P x):
    ∃Q R,retainedPiece parents rank Q R ∧ contains R x ∧ subrect R P:=by
  classical
  obtain ⟨y,hy,hBack⟩:=actualGenericPerturbation432 P x hx
  let S:=parents.filter (fun Q=>contains Q y)
  have hS:S.Nonempty:=⟨P,Finset.mem_filter.mpr ⟨hP,relInterior_contains P y hy.1⟩⟩
  let T:=S.image rank
  have hT:T.Nonempty:=hS.image rank
  obtain ⟨Q,hQ,hRank⟩:=Finset.mem_image.mp (Finset.min'_mem T hT)
  have hMin:∀Z∈S,rank Q≤rank Z:=by
    intro Z hZ
    rw [hRank]
    exact Finset.min'_le T _ (Finset.mem_image.mpr ⟨Z,hZ,rfl⟩)
  have hqp:Q∈parents ∧ contains Q y:=Finset.mem_filter.mp hQ
  have hyQ:=equalDimStrongGenericOther432 P Q y hy hqp.2
    ((hd P hP).trans (hd Q hqp.1).symm)
  have hg:genericInParent parents Q y:=⟨hyQ.1,by
    intro j hj c _;exact hyQ.2 j (by simpa [active] using hj) c⟩
  obtain ⟨R,hR,hyr⟩:=existsActualCutPieceAtGeneric parents Q y hg
  refine ⟨Q,R,⟨hqp.1,hR,?_⟩,hBack R (relInterior_contains R y hyr),?_⟩
  · intro Z hZ _ hRel
    have hz:Z∈S:=Finset.mem_filter.mpr ⟨hZ,relInterior_contains Z y (hRel y hyr)⟩
    exact hMin Z hz
  · exact actualCutPieceIncidentContainment parents Q R P hR hP y hyr (relInterior_contains P y hy.1)

theorem actualRetainedPassCovers432 (parents:Finset Rect)(rank:Rect→ℕ)
    (k:ℕ)(hd:∀P∈parents,dim P=k)
    (P:Rect)(hP:P∈parents)(x:Fin 4→ℚ)(hx:contains P x):
    ∃Q R,retainedPiece parents rank Q R ∧ contains R x:=by
  obtain ⟨Q,R,hr,hx',_⟩:=actualRetainedPassCoversContained432 parents rank k hd P hP x hx
  exact ⟨Q,R,hr,hx'⟩

#print axioms actualRetainedPassCoversContained432
#print axioms actualRetainedPassCovers432
end
end XuGap.ActualRepairRectCuts432
