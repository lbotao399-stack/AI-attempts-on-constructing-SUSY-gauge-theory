import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
namespace XuGap.NativeSchwartz
noncomputable section
variable {ι V W:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
/-- Original letter order is preserved: the leftmost letter acts last
on the remaining right word ket, as in Rectangular(7). -/
def originalShortWordAct851 (A:ι→(V→ₗ[ℂ]V)) (L:List ι)(v:V):V:=
  L.foldr (fun i w=>A i w) v
/-- One possible first-letter contraction removes a literal occurrence
and retains all other letters in original order, with the Koszul sign
for moving the contracted partner to the front. Repeated labels are
retained as separate occurrences. -/
structure OriginalShortPairChoice851 (ι:Type) where
  partner:ι
  rest:List ι
  sign:ℂ
def originalShortPairChoices851 : List ι→List (OriginalShortPairChoice851 ι)
  | []=>[]
  | a::L=> ⟨a,L,1⟩::(originalShortPairChoices851 L).map (fun c=>⟨c.partner,a::c.rest,-c.sign⟩)
@[simp] theorem originalShortWordAct_nil851 (A:ι→(V→ₗ[ℂ]V))(v:V):originalShortWordAct851 A [] v=v:=rfl
@[simp] theorem originalShortWordAct_cons851 (A:ι→(V→ₗ[ℂ]V))(a:ι)(L:List ι)(v:V):
    originalShortWordAct851 A (a::L) v=A a (originalShortWordAct851 A L v):=rfl
/-- Choice list has exactly one choice per occurrence. -/
theorem originalShortPairChoices_length851 (L:List ι):
    (originalShortPairChoices851 L).length=L.length:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>simp [originalShortPairChoices851,ih]
/-- Every choice removes just one occurrence; each pair recursion
strictly lowers the total word length by two. -/
theorem originalShortPairChoices_rest851 (L:List ι)(c:OriginalShortPairChoice851 ι)
    (hc:c∈originalShortPairChoices851 L):c.rest.length+1=L.length:=by
  induction L generalizing c with
  | nil=>simp [originalShortPairChoices851] at hc
  | cons a L ih=>
    simp only [originalShortPairChoices851,List.mem_cons,List.mem_map] at hc
    rcases hc with he|⟨d,hd,rfl⟩
    · subst c;rfl
    · have h:=ih d hd
      simp only [List.length_cons];omega

variable (A K E:ι→(V→ₗ[ℂ]V))(γ:ι→ι→ℂ)(v:V)
 (hkill:∀ l,K l v=0)
 (hCAR:∀ l m w,K l (A m w)+A m (K l w)=γ l m • w)
include hkill hCAR in
/-- Exact ordered first-annihilator identity from CAR and the actual
incoming ket annihilation. Each term is the literal original paired
word; no separately fitted Wick tensor or arbitrary Fock factorization. -/
theorem originalShortWickKill851 (l:ι)(L:List ι):
    K l (originalShortWordAct851 A L v)=
      ((originalShortPairChoices851 L).map (fun c=>(c.sign*γ l c.partner) • originalShortWordAct851 A c.rest v)).sum:=by
  induction L with
  | nil=>simpa [originalShortPairChoices851] using hkill l
  | cons a L ih=>
    have he:K l (A a (originalShortWordAct851 A L v))=
      γ l a • originalShortWordAct851 A L v-A a (K l (originalShortWordAct851 A L v)):=
        eq_sub_of_add_eq (hCAR l a _)
    rw [originalShortWordAct_cons851,he,ih]
    simp only [originalShortPairChoices851,List.map_cons,List.sum_cons,one_mul,List.map_map,Function.comp_def,
      originalShortWordAct_cons851,neg_mul,neg_smul]
    rw [map_list_sum,List.map_map,sub_eq_add_neg]
    let f:OriginalShortPairChoice851 ι→V:=fun c=> (c.sign*γ l c.partner) • A a (originalShortWordAct851 A c.rest v)
    have hneg:(-((originalShortPairChoices851 L).map f).sum)=((originalShortPairChoices851 L).map (fun c=>-f c)).sum:=by
      generalize originalShortPairChoices851 L=Z
      induction Z with
      | nil=>simp
      | cons c Z ih=>simp [ih,add_comm]
    simp only [Function.comp_def,map_smul]
    rw [hneg]
variable (hSplit:∀ l w,A l w=E l w+K l w)
 (T:V→ₗ[ℂ]W) (out:ι→(W→ₗ[ℂ]W))
 (hOpen:∀ l w,T (E l w)=out l (T w))
include hkill hCAR hSplit hOpen in
/-- Exact original partial Wick recursion after actual rectangular
transfer. The unmatched branch uses the same original open-end
intertwining; contracted partners keep their inherited order and
CAR signs. Finite unfolding is the original ordered pair expansion
for arbitrary fixed marked word length. -/
theorem originalShortWickTransferStep851 (l:ι)(L:List ι):
    T (originalShortWordAct851 A (l::L) v)=
      out l (T (originalShortWordAct851 A L v))+
      ((originalShortPairChoices851 L).map (fun c=>(c.sign*γ l c.partner) • T (originalShortWordAct851 A c.rest v))).sum:=by
  rw [originalShortWordAct_cons851,hSplit,map_add,hOpen,
    originalShortWickKill851 A K γ v hkill hCAR,map_list_sum,List.map_map]
  simp [Function.comp_def,map_smul]
#print axioms originalShortPairChoices_length851
#print axioms originalShortPairChoices_rest851
#print axioms originalShortWickKill851
#print axioms originalShortWickTransferStep851
end
end XuGap.NativeSchwartz
