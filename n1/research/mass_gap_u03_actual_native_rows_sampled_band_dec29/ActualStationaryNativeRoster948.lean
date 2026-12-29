import XuGap.ActualStationaryCountableRows948
import XuGap.ActualStationaryGeneratedRoster948

/-! Bind the SAME literal generated degree-one/two Family packets to
the original countable native RowTerm receiver. The mark list degree
determines the actual one/two factors; do not invent matrix entries.
The radius/winding and same coefficient-weight bounds are the actual
rooted generated geometry from the primary history. -/
noncomputable section
namespace XuGap.ActualStationaryNativeRoster948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualNativeStationaryRows XuGap.ActualStationaryCountableRows948
variable {X M L R:Type*}

def firstMark {k:ℕ} (A:Family X M L k) (hk:0<k) (i j:X) (l:L):M :=
  (A.marks i j l).get ⟨0,by rw [A.degree]; exact hk⟩

def secondMark (A:Family X M L 2) (i j:X) (l:L):M :=
  (A.marks i j l).get ⟨1,by rw [A.degree]; decide⟩

def term1 (A:Family X M L 1) (u:M→ℂ) (i j:X) (l:L)
    (r:ℕ) (w:Bool):RowTerm :=
  ⟨A.coefficient i j l,r,u (firstMark A (by decide) i j l),none,w⟩

def term2 (A:Family X M L 2) (u:M→ℂ) (i j:X) (l:L)
    (r:ℕ) (w:Bool):RowTerm :=
  ⟨A.coefficient i j l,r,u (firstMark A (by decide) i j l),some (u (secondMark A i j l)),w⟩

theorem term1_val (A:Family X M L 1) (u:M→ℂ) (i j:X) (l:L)
    (r:ℕ) (w:Bool):
    (term1 A u i j l r w).val=eval u (A.coefficient i j l) (A.marks i j l) := by
  have h:=A.degree i j l
  obtain ⟨x,e⟩:=List.length_eq_one_iff.mp h
  unfold term1 RowTerm.val firstMark eval
  simp [e]

theorem term2_val (A:Family X M L 2) (u:M→ℂ) (i j:X) (l:L)
    (r:ℕ) (w:Bool):
    (term2 A u i j l r w).val=eval u (A.coefficient i j l) (A.marks i j l) := by
  have h:=A.degree i j l
  obtain ⟨x,y,e⟩:=List.length_eq_two.mp h
  unfold term2 RowTerm.val firstMark secondMark eval
  simp [e,mul_assoc]

def nativeTerm (A:Family X M L 1) (B:Family X M R 2) (u:M→ℂ)
    (r:X→X→L⊕R→ℕ) (w:X→X→L⊕R→Bool)
    (i j:X) (l:L⊕R):RowTerm :=
  match l with
  | .inl a=>term1 A u i j a (r i j l) (w i j l)
  | .inr b=>term2 B u i j b (r i j l) (w i j l)

theorem native_raw_same (A:Family X M L 1) (B:Family X M R 2) (u:M→ℂ)
    (r:X→X→L⊕R→ℕ) (w:X→X→L⊕R→Bool)
    (ha:A.absRead u) (hb:B.absRead u) :
    countableRows (nativeTerm A B u r w)=A.read u+B.read u := by
  ext i j
  let f:L⊕R→ℂ:=fun l=>(nativeTerm A B u r w i j l).val
  have hL:Summable (f ∘ Sum.inl) := by
    refine (ha i j).of_norm.congr ?_
    intro a
    exact (term1_val A u i j a _ _).symm
  have hR:Summable (f ∘ Sum.inr) := by
    refine (hb i j).of_norm.congr ?_
    intro a
    exact (term2_val B u i j a _ _).symm
  change ∑' l,f l=(∑' a,eval u (A.coefficient i j a) (A.marks i j a))+
    (∑' b,eval u (B.coefficient i j b) (B.marks i j b))
  rw [Summable.tsum_sum hL hR]
  congr 1
  · exact tsum_congr (fun a=>term1_val A u i j a _ _)
  · exact tsum_congr (fun a=>term2_val B u i j a _ _)

def preCoeff (A:Family X M L 1) (B:Family X M R 2)
    (i j:X) (l:L⊕R):ℂ:=Sum.elim (A.coefficient i j) (B.coefficient i j) l


theorem native_term_radius (A:Family X M L 1) (B:Family X M R 2) (u:M→ℂ)
    (r:X→X→L⊕R→ℕ) (w:X→X→L⊕R→Bool)
    (i j:X) (l:L⊕R):
    (nativeTerm A B u r w i j l).radius=r i j l := by cases l <;> rfl

end XuGap.ActualStationaryNativeRoster948
end
#print axioms XuGap.ActualStationaryNativeRoster948.term1_val
#print axioms XuGap.ActualStationaryNativeRoster948.term2_val
#print axioms XuGap.ActualStationaryNativeRoster948.native_raw_same

#print axioms XuGap.ActualStationaryNativeRoster948.native_term_radius
