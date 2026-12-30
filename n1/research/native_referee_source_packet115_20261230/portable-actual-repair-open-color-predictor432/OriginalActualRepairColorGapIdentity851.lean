import OriginalActualRepairColorInterior851
import OriginalActualRepairColorReverse851
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic

/-! Direct full open deletion identity (118.3), original four-color
insertion law. Positional deletion recursion, not an assumed
normalized gap or arbitrary proper-color law. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

def gapConstant : ℕ→ℕ→ℕ
  | 0,n=>4+2*n
  | m+1,0=>4+2*(m+1)
  | m+1,n+1=>gapConstant m (n+1)+gapConstant (m+1) n
termination_by m n=>m+n

theorem gapConstantLeft (n:ℕ):gapConstant 0 n=4+2*n:=by rw [gapConstant]
theorem gapConstantRight (m:ℕ):gapConstant m 0=4+2*m:=by cases m <;> rw [gapConstant]
theorem gapConstantInterior (m n:ℕ):
    gapConstant (m+1) (n+1)=gapConstant m (n+1)+gapConstant (m+1) n:=by rw [gapConstant]

theorem trailingDeletion (w:List Color):gapSum w []=(4+2*w.length)*B w:=by
  have h:gapSum w []=leadSum w.reverse:=by
    unfold gapSum leadSum
    apply Finset.sum_congr rfl
    intro b _
    rw [←BReverse (w++[b]),List.reverse_append]
    rfl
  rw [h,actualLeadingDeletion,List.length_reverse,BReverse]

theorem gapBadLeft (x y:List Color)(h:¬Proper x):gapSum x y=0:=by
  unfold gapSum
  apply Finset.sum_eq_zero
  intro b _
  exact Bbad _ (fun hb=>h (properAppendLeft x (b::y) hb))

theorem gapBadRight (x y:List Color)(h:¬Proper y):gapSum x y=0:=by
  unfold gapSum
  apply Finset.sum_eq_zero
  intro b _
  exact Bbad _ (fun hb=>h (properAppendRight (x++[b]) y (by simpa [List.append_assoc] using hb)))

theorem existsLast (w:List Color)(hn:w≠[]):∃x a,w=x++[a]:=by
  cases h:w.reverse with
  | nil=>
    have he : w=[] := by
      rw [←List.reverse_reverse w,h]
      rfl
    exact (hn he).elim
  | cons a x=>
    refine ⟨x.reverse,a,?_⟩
    rw [←List.reverse_reverse w,h,List.reverse_cons]

theorem actualOpenGapDeletion (x y:List Color):
    gapSum x y=gapConstant x.length y.length*B x*B y:=by
  induction hn:x.length+y.length using Nat.strong_induction_on generalizing x y with
  | h n ih=>
    by_cases hx0:x=[]
    · subst x
      change leadSum y=gapConstant 0 y.length*B []*B y
      rw [actualLeadingDeletion,gapConstantLeft,Bempty,mul_one]
    · by_cases hy0:y=[]
      · subst y
        rw [trailingDeletion,List.length_nil,gapConstantRight,Bempty,mul_one]
      · by_cases hx:Proper x
        · by_cases hy:Proper y
          · obtain ⟨x0,a,he⟩:=existsLast x hx0
            subst x
            cases y with
            | nil=>contradiction
            | cons c y0=>
              rw [interiorDeletion x0 y0 a c hx hy]
              have hL:((deletions (x0++[a])).map (fun z=>gapSum z (c::y0))).sum=
                   gapConstant x0.length (y0.length+1)*B (c::y0)*B (x0++[a]):=by
                rw [BwholeRec (x0++[a]) (by simp) hx,←List.sum_map_mul_left]
                congr 1
                apply List.map_congr_left
                intro z hz
                have hd:=deletionLength (x0++[a]) z hz
                have hlen:z.length=x0.length:=by simp at hd; omega
                have hlt:z.length+(c::y0).length<n:=by simp at hn ⊢; omega
                have hh:=ih _ hlt z (c::y0) rfl
                rw [hh]
                simp only [hlen,List.length_cons]
                ring
              have hR:((deletions (c::y0)).map (fun z=>gapSum (x0++[a]) z)).sum=
                   gapConstant (x0.length+1) y0.length*B (x0++[a])*B (c::y0):=by
                rw [BwholeRec (c::y0) (by simp) hy,←List.sum_map_mul_left]
                congr 1
                apply List.map_congr_left
                intro z hz
                have hd:=deletionLength (c::y0) z hz
                have hlen:z.length=y0.length:=by simp at hd; omega
                have hlt:(x0++[a]).length+z.length<n:=by simp at hn ⊢; omega
                have hh:=ih _ hlt (x0++[a]) z rfl
                rw [hh]
                simp [hlen]
              rw [hL,hR]
              have hlx:(x0++[a]).length=x0.length+1:=by simp
              have hly:(c::y0).length=y0.length+1:=by simp
              rw [hlx,hly]
              rw [gapConstantInterior]
              ring
          · rw [gapBadRight x y hy,Bbad y hy,mul_zero]
        · rw [gapBadLeft x y hx,Bbad x hx,mul_zero,zero_mul]

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.trailingDeletion
#print axioms XuGap.ActualRepairColorWord851.actualOpenGapDeletion
