import OriginalActualSelectedGramWindowBinding851
import ActualOldOccupiedPhysicalPrincipalMargin432

/-! Original (10.29)-(10.31) actual mean identity on the true
selected window. The whole selected affine Gram and source
include rows crossing the patch. Compare to the actual
empty-seed stationary alin, not a new arbitrary mean.
Exact signed residual plus exterior-window leakage, followed
by its direct absolute bound. Source only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 ActualSelectedGramWindowBinding851
open scoped Matrix BigOperators
noncomputable section
variable {I G RR:Type}[Fintype G][DecidableEq G][Fintype RR]
variable (w:Windows I G)(A:Rows G RR)(i:I)

def actualOldSelectedWindowResidual432(a:G→ℝ)(x:G):ℝ:=
  (fullSelectedGram w A).mulVec a x+fullSelectedSource w A x

def actualOldSelectedWindowExterior432(a:G→ℝ)(x:w.patch i):ℝ:=
  ∑y:{y:G//y∉w.patch i},fullSelectedGram w A x.val y.val*a y.val

theorem actualOldSelectedWindowLocalResidualSplit432(a:G→ℝ)(x:w.patch i):
    actualOldSelectedWindowResidual432 w A a x.val=
      (∑y:w.patch i,w.gram A i x y*a y.val)+w.source A i x+
      actualOldSelectedWindowExterior432 w A i a x:=by
  classical
  unfold actualOldSelectedWindowResidual432 actualOldSelectedWindowExterior432
  simp only [Matrix.mulVec,dotProduct,actualSourceRestriction,actualGramPrincipal,
    windowEmbedding,actualWindow,Matrix.submatrix_apply]
  rw [←Finset.sum_attach,←Finset.sum_filter_add_sum_filter_not
    (s:=(Finset.univ:Finset G)) (p:=fun y=>y∈w.patch i)]
  simp only [Finset.sum_attach]
  ring

theorem actualOldSelectedWindowGramSym432(x y:w.patch i):
    w.gram A i x y=w.gram A i y x:=by
  by_cases h:x=y <;> simp [Windows.gram,h,Ne.symm h,mul_comm]

theorem actualOldSelectedWindowColumnDot432(a:G→ℝ)
    (hSolve:∀y:w.patch i,∑x:w.patch i,w.gram A i y x*w.col A i x=
      if y=w.origin i then 1 else 0):
    (∑x:w.patch i,w.col A i x*(∑y:w.patch i,w.gram A i x y*a y.val))=
      a (w.loc i):=by
  classical
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑y:w.patch i,(∑x:w.patch i,w.gram A i y x*w.col A i x)*a y.val:=by
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [actualOldSelectedWindowGramSym432 w A i x y]
      ring
    _=_:=by simp [hSolve,Windows.origin]

/-- Literal original signed mean error identity, with the
true full row residual and one exterior-window term. -/
theorem actualOldSelectedWindowMeanError432(a:G→ℝ)
    (hSolve:∀y:w.patch i,∑x:w.patch i,w.gram A i y x*w.col A i x=
      if y=w.origin i then 1 else 0):
    w.mean A i-a (w.loc i)=
      -(∑x:w.patch i,w.col A i x*actualOldSelectedWindowResidual432 w A a x.val)+
        ∑x:w.patch i,w.col A i x*actualOldSelectedWindowExterior432 w A i a x:=by
  simp_rw [actualOldSelectedWindowLocalResidualSplit432 w A i a]
  simp only [mul_add,Finset.sum_add_distrib,Windows.mean]
  rw [actualOldSelectedWindowColumnDot432 w A i a hSolve]
  ring

/-- Direct absolute receiver of the actual fixed window residual:
first term uses the full selected residual, second the *actual*
exterior-weighted column sum. Original same-field empty-seed
stationary cancellation and physical exponential window estimates
supply these numbers, not a stationarity assertion on frozen holes. -/
theorem actualOldSelectedWindowMeanErrorPrice432(a:G→ℝ)
    (hSolve:∀y:w.patch i,∑x:w.patch i,w.gram A i y x*w.col A i x=
      if y=w.origin i then 1 else 0)
    (L ε tail:ℝ)(hL:0≤L)(hε:0≤ε)
    (hCol:∑x:w.patch i,|w.col A i x|≤L)
    (hRes:∀x:w.patch i,|actualOldSelectedWindowResidual432 w A a x.val|≤ε)
    (hTail:∑x:w.patch i,|w.col A i x|*
      |actualOldSelectedWindowExterior432 w A i a x|≤tail):
    |w.mean A i-a (w.loc i)|≤L*ε+tail:=by
  rw [actualOldSelectedWindowMeanError432 w A i a hSolve]
  have h1:=Finset.abs_sum_le_sum_abs
    (fun x:w.patch i=>w.col A i x*actualOldSelectedWindowResidual432 w A a x.val) Finset.univ
  have h2:=Finset.abs_sum_le_sum_abs
    (fun x:w.patch i=>w.col A i x*actualOldSelectedWindowExterior432 w A i a x) Finset.univ
  simp_rw [abs_mul] at h1 h2
  have h3:(∑x:w.patch i,|w.col A i x|*|actualOldSelectedWindowResidual432 w A a x.val|)≤L*ε:=by
    calc
      _≤∑x:w.patch i,|w.col A i x|*ε:=
        Finset.sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (hRes x) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hCol hε
  have h4:=abs_add_le (-(∑x:w.patch i,w.col A i x*actualOldSelectedWindowResidual432 w A a x.val))
    (∑x:w.patch i,w.col A i x*actualOldSelectedWindowExterior432 w A i a x)
  rw [abs_neg] at h4
  exact h4.trans (add_le_add (h1.trans h3) (h2.trans hTail))

end
end Step17Source.Occupied.Marked