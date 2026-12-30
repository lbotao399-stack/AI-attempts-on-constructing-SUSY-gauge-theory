import OriginalActualRepairCyclicMarginal851
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! The actual finite normalized instruction law: positional word
reindexing is an equivalence on ALL four-color arrays. Both true
deletion identities generate the marginal normalizers, never an
independently supplied distribution or assumed independence. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

abbrev Words (n:ℕ):=Fin n→Color

def appendWordEquiv (m n:ℕ):(Words m×Words n)≃Words (m+n) where
  toFun p:=Fin.append p.1 p.2
  invFun f:=(fun i=>f (Fin.castAdd n i),fun i=>f (Fin.natAdd m i))
  left_inv p:=by
    apply Prod.ext <;> funext i <;> simp [Fin.append_left,Fin.append_right]
  right_inv f:=Fin.append_castAdd_natAdd

def gapWordEquiv (m n:ℕ):(Words m×(Color×Words n))≃Words (m+(n+1)):=
  ((Equiv.refl (Words m)).prodCongr (Fin.consEquiv (fun _ :Fin (n+1)=>Color))).trans
    (appendWordEquiv m (n+1))

theorem gapWordRead (m n:ℕ)(x:Words m)(b:Color)(y:Words n):
    List.ofFn (gapWordEquiv m n (x,b,y))=List.ofFn x++b::List.ofFn y:=by
  change List.ofFn (Fin.append x (Fin.cons b y))=_
  rw [List.ofFn_fin_append,List.ofFn_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

def Zopen (n:ℕ):ℕ:=∑ x:Words n,B (List.ofFn x)
def Zcyc (n:ℕ):ℕ:=∑ x:Words n,C (List.ofFn x)

theorem openGapPartition (m n:ℕ):
    Zopen (m+(n+1))=gapConstant m n*Zopen m*Zopen n:=by
  unfold Zopen
  have hsum:(∑ w:Words (m+(n+1)), B (List.ofFn w))=
      ∑ t:Words m×(Color×Words n), B (List.ofFn t.1++t.2.1::List.ofFn t.2.2):=by
    symm
    exact Fintype.sum_equiv (gapWordEquiv m n) _ _ (fun t=>(gapWordRead m n t.1 t.2.1 t.2.2).symm ▸ rfl)
  rw [hsum,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc
    _=∑ x:Words m,∑ y:Words n,∑ b:Color,B (List.ofFn x++b::List.ofFn y):=by
      apply Finset.sum_congr rfl;intro x _;rw [Finset.sum_comm]
    _=∑ x:Words m,∑ y:Words n,gapConstant m n*B (List.ofFn x)*B (List.ofFn y):=by
      apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro y _
      have h:=actualOpenGapDeletion (List.ofFn x) (List.ofFn y)
      simpa [gapSum] using h
    _=_:=by
      simp_rw [←Finset.mul_sum,←Finset.sum_mul]
      have h:(∑ i:Words m,gapConstant m n*B (List.ofFn i))=gapConstant m n*(∑ i:Words m,B (List.ofFn i)):=by rw [Finset.mul_sum]
      rw [h]

theorem ZopenRec (n:ℕ):Zopen (n+1)=(4+2*n)*Zopen n:=by
  have h0:Zopen 0=1:=by
    unfold Zopen
    rw [Fintype.sum_unique]
    simp [Bempty]
  have h:=openGapPartition 0 n
  rwa [Nat.zero_add,gapConstantLeft,h0,mul_one] at h

theorem ZopenPositive (n:ℕ):0<Zopen n:=by
  induction n with
  | zero=>
    unfold Zopen
    rw [Fintype.sum_unique]
    simp [Bempty]
  | succ n ih=>rw [ZopenRec];positivity

theorem cycPartition (n:ℕ)(hn:0<n):Zcyc (n+1)=6*Zopen n:=by
  unfold Zcyc Zopen
  have hsum:(∑ w:Words (n+1),C (List.ofFn w))=
    ∑ t:Color×Words n,C (t.1::List.ofFn t.2):=by
    symm
    apply Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (n+1)=>Color))
    intro t
    change C (t.1::List.ofFn t.2)=C (List.ofFn (Fin.cons t.1 t.2))
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  rw [hsum,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _=∑ x:Words n,6*B (List.ofFn x):=by
      apply Finset.sum_congr rfl
      intro x _
      exact actualCyclicGapDeletion _ (by intro he; have h:=congrArg List.length he; simp at h;omega)
    _=_:=by rw [Finset.mul_sum]

theorem ZcycPositive (n:ℕ)(hn:0<n):0<Zcyc (n+1):=by
  rw [cycPartition n hn]
  exact Nat.mul_pos (by decide) (ZopenPositive n)

def openLaw (n:ℕ)(x:Words n):ℝ:=(B (List.ofFn x):ℝ)/Zopen n
def cycLaw (n:ℕ)(x:Words n):ℝ:=(C (List.ofFn x):ℝ)/Zcyc n

theorem openLawGapIndependent (m n:ℕ)(x:Words m)(y:Words n):
    (∑ b:Color,openLaw (m+(n+1)) (gapWordEquiv m n (x,b,y)))=
      openLaw m x*openLaw n y:=by
  have hz:(Zopen (m+(n+1)):ℝ)≠0:=by exact_mod_cast (ZopenPositive _).ne'
  have hm:(Zopen m:ℝ)≠0:=by exact_mod_cast (ZopenPositive m).ne'
  have hn:(Zopen n:ℝ)≠0:=by exact_mod_cast (ZopenPositive n).ne'
  have hgap: (gapConstant m n:ℝ)≠0:=by
    intro h
    have hp:=openGapPartition m n
    have hh:gapConstant m n=0:=by exact_mod_cast h
    rw [hh,zero_mul,zero_mul] at hp
    exact (ZopenPositive _).ne' hp
  unfold openLaw
  simp_rw [gapWordRead,←Finset.sum_div]
  have h:=actualOpenGapDeletion (List.ofFn x) (List.ofFn y)
  simp only [gapSum,List.length_ofFn] at h
  have h' : (∑ b:Color,(B (List.ofFn x++b::List.ofFn y):ℝ))=
     (gapConstant m n:ℝ)*B (List.ofFn x)*B (List.ofFn y):=by exact_mod_cast h
  rw [h',openGapPartition]
  push_cast
  field_simp

theorem cycLawGapOpen (n:ℕ)(hn:0<n)(x:Words n):
    (∑ b:Color,cycLaw (n+1) (Fin.cons b x))=openLaw n x:=by
  unfold cycLaw openLaw
  simp_rw [List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,←Finset.sum_div]
  have h:=actualCyclicGapDeletion (List.ofFn x) (by intro he;have hh:=congrArg List.length he;simp at hh;omega)
  have h':(∑ b:Color,(C (b::List.ofFn x):ℝ))=6*B (List.ofFn x):=by exact_mod_cast h
  rw [h',cycPartition n hn]
  push_cast
  have hz:(Zopen n:ℝ)≠0:=by exact_mod_cast (ZopenPositive n).ne'
  field_simp

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.gapWordRead
#print axioms XuGap.ActualRepairColorWord851.openGapPartition
#print axioms XuGap.ActualRepairColorWord851.ZopenPositive
#print axioms XuGap.ActualRepairColorWord851.cycPartition
#print axioms XuGap.ActualRepairColorWord851.openLawGapIndependent
#print axioms XuGap.ActualRepairColorWord851.cycLawGapOpen
