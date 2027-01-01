import Step05ActualComparisonStableModeGrouping432

/-! Literal original groupedRawSign applied to every true mode in its
declared order. Whole comparison symbol factors across different modes
ONLY by their literal orthogonality, not by region. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open CliffordAlgebra XuGap.MagneticFock947 Step17Source.Occupied.HardTwo
variable {n:ℕ}

def groupedRawSign (l : List (RawComparisonSlot944 n)) : List (Fin n) → ℂ
  | []=>1
  | i::is=>originalRawGroupSign944 i l *
     groupedRawSign (l.filter fun z=>!(z.1==i)) is

variable {V:Type*} [AddCommGroup V] [Module ℂ V]

theorem actualComparisonModeWordAppend432 (Q:QuadraticForm ℂ V)
    (v:RawComparisonSlot944 n→V)(l r:List (RawComparisonSlot944 n)):
    actualComparisonModeWord432 Q v (l++r)=
      actualComparisonModeWord432 Q v l*actualComparisonModeWord432 Q v r:=by
  simp [actualComparisonModeWord432,actualComparisonCliffordVectorWord432,List.map_append,List.prod_append]

theorem actualComparisonWholeGroupedModeSymbol432 (Q:QuadraticForm ℂ V)
    (B:LinearMap.BilinForm ℂ V)
    (hB:B.toQuadraticMap=(0:QuadraticForm ℂ V)-Q)
    (v:RawComparisonSlot944 n→V)
    (hAnti:∀ z w,z.1≠w.1→
      CliffordAlgebra.ι Q (v z)*CliffordAlgebra.ι Q (v w)=
        -(CliffordAlgebra.ι Q (v w)*CliffordAlgebra.ι Q (v z)))
    (hOrth:∀ z w,z.1≠w.1→B (v z) (v w)=0)
    (l:List (RawComparisonSlot944 n))(is:List (Fin n))
    (hnd:is.Nodup) (his:∀ z∈l,z.1∈is):
    changeForm hB (actualComparisonModeWord432 Q v l)=
      groupedRawSign l is •
        (is.map fun i=>changeForm hB
          (actualComparisonModeWord432 Q v (l.filter fun z=>z.1==i))).prod :=by
  induction is generalizing l with
  | nil =>
    have hl:l=[]:=by
      cases l with
      | nil=>rfl
      | cons z l=>have hh:=his z (by simp); simp at hh
    subst l
    simp [groupedRawSign,actualComparisonModeWord432,actualComparisonCliffordVectorWord432]
  | cons i is ih =>
    let a:=l.filter fun z=>z.1==i
    let r:=l.filter fun z=>!(z.1==i)
    have ha:∀ z∈a,z.1=i:=by intro z hz; simpa [a] using (List.mem_filter.mp hz).2
    have hr:∀ z∈r,z.1≠i:=by
      intro z hz hzi
      have hh:(!(z.1==i))=true:=(List.mem_filter.mp hz).2
      simp [hzi] at hh
    have hres:∀ z∈r,z.1∈is:=by
      intro z hz
      have hmem:=his z (List.mem_filter.mp hz).1
      exact (List.mem_cons.mp hmem).resolve_left (hr z hz)
    have hh:∀ x∈a.map v,∀ y∈r.map v,B x y=0:=by
      intro x hx y hy
      rcases List.mem_map.mp hx with ⟨z,hz,rfl⟩
      rcases List.mem_map.mp hy with ⟨w,hw,rfl⟩
      exact hOrth z w (fun he=>hr w hw (he.symm.trans (ha z hz)))
    have hgroup:=actualComparisonStableModeGrouping432 Q v hAnti i l
    change actualComparisonModeWord432 Q v l=
      originalRawGroupSign944 i l • (actualComparisonModeWord432 Q v a*actualComparisonModeWord432 Q v r) at hgroup
    rw [hgroup,map_smul,←actualComparisonModeWordAppend432]
    change originalRawGroupSign944 i l •
      changeForm hB (actualComparisonCliffordVectorWord432 Q ((a++r).map v))=_
    rw [List.map_append,actualComparisonWholeSymbolOrthogonalAppend432 Q B hB _ _ hh]
    change originalRawGroupSign944 i l •
      (changeForm hB (actualComparisonModeWord432 Q v a)*
        changeForm hB (actualComparisonModeWord432 Q v r))=_
    rw [ih r (List.nodup_cons.mp hnd).2 hres]
    have hf:∀ j∈is,r.filter (fun z=>z.1==j)=l.filter (fun z=>z.1==j):=by
      intro j hj
      have hji:j≠i:=fun he=>(List.nodup_cons.mp hnd).1 (he ▸ hj)
      unfold r
      rw [List.filter_filter]
      apply List.filter_congr
      intro z hz
      by_cases hzj:z.1=j
      · simp [hzj,hji]
      · simp [hzj]
    have hm:(is.map fun j=>changeForm hB
          (actualComparisonModeWord432 Q v (r.filter fun z=>z.1==j)))=
        (is.map fun j=>changeForm hB
          (actualComparisonModeWord432 Q v (l.filter fun z=>z.1==j))):=by
      apply List.map_congr_left
      intro j hj
      rw [hf j hj]
    rw [hm]
    simp [groupedRawSign,a,r,mul_smul_comm,smul_smul]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualComparisonWholeGroupedModeSymbol432
