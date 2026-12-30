import OriginalActualRepairColorNormalized851
import Mathlib.Tactic

/-! Actual normalized insertion law on all finite separated runs.
Recursive splits use an actual unobserved position and exact finite
word equivalences; no statistical factorization of interacting fields. -/
namespace XuGap.ActualRepairColorWord851
open scoped BigOperators
noncomputable section

theorem openLawMass (n:ℕ):∑ x:Words n,openLaw n x=1:=by
  unfold openLaw
  rw [←Finset.sum_div]
  have h:(∑ x:Words n,(B (List.ofFn x):ℝ))=Zopen n:=by exact_mod_cast rfl
  rw [h,div_self]
  exact_mod_cast (ZopenPositive n).ne'

theorem cycLawMass (n:ℕ)(hn:0<n):∑ x:Words (n+1),cycLaw (n+1) x=1:=by
  unfold cycLaw
  rw [←Finset.sum_div]
  have h:(∑ x:Words (n+1),(C (List.ofFn x):ℝ))=Zcyc (n+1):=by exact_mod_cast rfl
  rw [h,div_self]
  exact_mod_cast (ZcycPositive n hn).ne'

def openExpectation (n:ℕ)(f:Words n→ℝ):ℝ:=∑ x,openLaw n x*f x

def splitTest (m n:ℕ)(f:Words m→ℝ)(g:Words n→ℝ)(w:Words (m+(n+1))):ℝ:=
  f ((gapWordEquiv m n).symm w).1*g ((gapWordEquiv m n).symm w).2.2

theorem actualGapExpectation (m n:ℕ)(f:Words m→ℝ)(g:Words n→ℝ):
    openExpectation (m+(n+1)) (splitTest m n f g)=openExpectation m f*openExpectation n g:=by
  unfold openExpectation splitTest
  have hsum:(∑ x:Words (m+(n+1)),openLaw (m+(n+1)) x*
      (f ((gapWordEquiv m n).symm x).1*g ((gapWordEquiv m n).symm x).2.2))=
      ∑ t:Words m×(Color×Words n),openLaw (m+(n+1)) (gapWordEquiv m n t)*(f t.1*g t.2.2):=by
    symm
    exact Fintype.sum_equiv (gapWordEquiv m n) _ _ (by intro t;simp)
  rw [hsum,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  calc
    _=∑ x:Words m,∑ y:Words n,∑ b:Color,
        openLaw (m+(n+1)) (gapWordEquiv m n (x,b,y))*(f x*g y):=by
      apply Finset.sum_congr rfl;intro x _;rw [Finset.sum_comm]
    _=∑ x:Words m,∑ y:Words n,(openLaw m x*f x)*(openLaw n y*g y):=by
      apply Finset.sum_congr rfl;intro x _
      apply Finset.sum_congr rfl;intro y _
      rw [←Finset.sum_mul,openLawGapIndependent]
      ring
    _=_:=by rw [Finset.sum_mul];simp_rw [Finset.mul_sum]

/-- A genuine cut at one unobserved site of a cyclic word. -/
theorem actualCyclicCutExpectation (n:ℕ)(hn:0<n)(f:Words n→ℝ):
    (∑ w:Words (n+1),cycLaw (n+1) w*f (Fin.tail w))=openExpectation n f:=by
  unfold openExpectation
  have hsum:(∑ w:Words (n+1),cycLaw (n+1) w*f (Fin.tail w))=
    ∑ t:Color×Words n,cycLaw (n+1) (Fin.cons t.1 t.2)*f t.2:=by
    symm
    apply Fintype.sum_equiv (Fin.consEquiv (fun _:Fin (n+1)=>Color))
    intro t
    rfl
  rw [hsum,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro x _
  change (∑ b:Color,cycLaw (n+1) (Fin.cons b x)*f x)=openLaw n x*f x
  rw [←Finset.sum_mul,cycLawGapOpen n hn]

/-- Actual disjoint observed runs, with each binary cut consuming
one literal unobserved site of the original finite word. -/
inductive CutTree : ℕ→Type
 | leaf (n:ℕ)(f:Words n→ℝ):CutTree n
 | join (m n:ℕ)(left:CutTree m)(right:CutTree n):CutTree (m+(n+1))

def treeTest : {n:ℕ}→CutTree n→Words n→ℝ
 | _,.leaf _ f=>f
 | _,.join m n a b=>splitTest m n (treeTest a) (treeTest b)

def runProduct : {n:ℕ}→CutTree n→ℝ
 | _,.leaf n f=>openExpectation n f
 | _,.join _ _ a b=>runProduct a*runProduct b

theorem actualSeparatedRuns {n:ℕ}(t:CutTree n):
    openExpectation n (treeTest t)=runProduct t:=by
  induction t with
  | leaf=>rfl
  | join m n a b ha hb=>
    change openExpectation (m+(n+1)) (splitTest m n (treeTest a) (treeTest b))=_
    rw [actualGapExpectation,ha,hb]
    rfl

theorem actualCyclicSeparatedRuns {n:ℕ}(hn:0<n)(t:CutTree n):
    (∑ w:Words (n+1),cycLaw (n+1) w*treeTest t (Fin.tail w))=runProduct t:=by
  rw [actualCyclicCutExpectation n hn,actualSeparatedRuns]

end
end XuGap.ActualRepairColorWord851
#print axioms XuGap.ActualRepairColorWord851.openLawMass
#print axioms XuGap.ActualRepairColorWord851.cycLawMass
#print axioms XuGap.ActualRepairColorWord851.actualGapExpectation
#print axioms XuGap.ActualRepairColorWord851.actualCyclicCutExpectation
#print axioms XuGap.ActualRepairColorWord851.actualSeparatedRuns
#print axioms XuGap.ActualRepairColorWord851.actualCyclicSeparatedRuns
