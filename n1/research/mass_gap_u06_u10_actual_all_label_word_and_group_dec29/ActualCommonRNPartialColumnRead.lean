import XuGap.OriginalRNClosureReadOps851
noncomputable section
open Set
namespace XuGap
variable {X Y:Type} [NormedRing X] [NormedAlgebra ℂ X] [CompleteSpace X]
 [NormedRing Y] [NormedAlgebra ℂ Y] [CompleteSpace Y]
 (B:ℕ→X) (R:closure (range B)→Y)
 (hAdd:∀ (x y:closure (range B)),(x:X)+(y:X)∈closure (range B))
 (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:X)∈closure (range B))
 (hA:∀ x y:closure (range B),R ⟨(x:X)+(y:X),hAdd x y⟩=R x+R y)
 (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:X),hSmul c x⟩=c•R x)
include hAdd hSmul hA hS in
omit [CompleteSpace X] [CompleteSpace Y] in
theorem actualRNPartialColumnRead (a:ℕ→X) (b:ℕ→Y)
    (h:∀ i,OriginalRNReadEq851 B R (a i) (b i)) (n:ℕ):
    OriginalRNReadEq851 B R (∑ j∈Finset.range n,a j) (∑ j∈Finset.range n,b j):=by
  induction n with
  | zero=>
    obtain ⟨hm,hr⟩:=h 0
    simp only [Finset.range_zero,Finset.sum_empty]
    have hz:=hSmul 0 ⟨a 0,hm⟩
    refine ⟨by simpa using hz,?_⟩
    simpa using hS 0 ⟨a 0,hm⟩
  | succ n ih=>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    obtain ⟨hm,hr⟩:=ih
    obtain ⟨hm',hr'⟩:=h n
    exact ⟨hAdd ⟨_,hm⟩ ⟨_,hm'⟩, (hA ⟨_,hm⟩ ⟨_,hm'⟩).trans (by rw [hr,hr'])⟩
#print axioms XuGap.actualRNPartialColumnRead
end XuGap
