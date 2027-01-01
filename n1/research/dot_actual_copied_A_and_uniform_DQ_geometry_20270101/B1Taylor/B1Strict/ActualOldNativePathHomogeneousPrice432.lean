import ActualOldNativePathTaylorOccurrences432
import Mathlib.Data.Nat.Choose.Bounds

/-! Exact marked occurrence counts for each homogeneous order of
the actual translation product. These are list occurrences,
so repeated directions keep their binomial multiplicities. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851

theorem actualOldListAbsSumCap432 {A:Type}(l:List A)(f:A→ℝ)(B:ℝ)
    (h:∀x∈l,|f x|≤B):
    |(l.map f).sum|≤(l.length:ℝ)*B:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      _≤|f a|+|(l.map f).sum|:=abs_add_le _ _
      _≤B+(l.length:ℝ)*B:=add_le_add (h a (by simp)) (ih fun x hx=>h x (by simp [hx]))
      _=_:=by ring

def actualOldPathHomogeneous432 {A:Type}(s:A→LiftVector)(p:List A)(k:ℕ)(f:LiftVector→ℝ)(r:LiftVector):ℝ:=
  ((p.sublistsLen k).map (fun d=>actualOldPathOrderedDiff432 s d.reverse f r)).sum

theorem actualOldPathHomogeneousPrice432 {A:Type}(s:A→LiftVector)(p:List A)(k:ℕ)
    (f:LiftVector→ℝ)(r:LiftVector)(B:ℝ)(hB:0≤B)
    (h:∀d:List A,d.length=k→|actualOldPathOrderedDiff432 s d f r|≤B):
    |actualOldPathHomogeneous432 s p k f r|≤(p.length:ℝ)^k*B:=by
  unfold actualOldPathHomogeneous432
  have hh:=actualOldListAbsSumCap432 (p.sublistsLen k)
    (fun d=>actualOldPathOrderedDiff432 s d.reverse f r) B
      (fun d hd=>h d.reverse (by simpa using (List.mem_sublistsLen.mp hd).2))
  rw [List.length_sublistsLen] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow p.length k) hB)

theorem actualOldFarOrderAbsorb432(L d:ℝ)(hL:0<L)(hd:L≤d)(i P:ℕ)(hi:i≤P):
    d^i/L^i≤d^P/L^P:=by
  rw [←div_pow,←div_pow]
  exact pow_le_pow_right₀ ((le_div_iff₀ hL).2 (by simpa using hd)) hi

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPathHomogeneousPrice432
#print axioms Step17Source.Occupied.Marked.actualOldFarOrderAbsorb432
