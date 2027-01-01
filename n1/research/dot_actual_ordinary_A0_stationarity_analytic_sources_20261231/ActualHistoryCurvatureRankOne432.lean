import ActualRegularHistoryPoleSeamAlgebra432
import ActualHistoryExteriorD2D1432

/-! Literal curvature Hessian on actual sorted 2-faces and actual
meromorphic diagonal covariance. No uniform inverse premise. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualHistCurvatureK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=
  histD1star p*actualRegularHsymbol S p*histD1 p

def actualHistRankOneK432 (S:ActualDiagonalPoleSplit)(p:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=
  fun i j=>(if i=j then (S.Gmer p i)⁻¹ else 0)-
    (histQ p i/S.Gmer p i)*(histQstar p j/S.Gmer p j)/
      actualHistoryMerRho432 S p

theorem actualHistHentryMer432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (i j:Fin 4)(hij:i≠j)
    (hs:S.s p≠0)(hb:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hchain:(∑i:Fin 4,histQ p i*histQstar p i/S.a p i)=
      S.s p/(S.b p*S.b (-p))):
    actualRegularHentry S p ⟨{i,j},by simp [hij]⟩=
      1/(S.Gmer p i*S.Gmer p j*actualHistoryMerRho432 S p):=by
  unfold actualRegularHentry
  simp only [Finset.prod_insert,Finset.mem_singleton,not_false_eq_true,hij,
    Finset.prod_singleton]
  rw [←actualRegularHSeamDenominator432 S p hs hb ha hG hchain i j]
  ring

/-- This finite six-face calculation is the actual signed exterior
curvature Gram. At the pole use the native regular symbols, not this
rank-one meromorphic division. -/
theorem actualHistCurvatureKRankOne432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hs:S.s p≠0)(hb:S.b p*S.b (-p)≠0)
    (ha:∀i,S.a p i≠0)(hG:∀i,S.Ghat p i≠0)
    (hr:actualHistoryMerRho432 S p≠0)
    (hchain:(∑i:Fin 4,histQ p i*histQstar p i/S.a p i)=
      S.s p/(S.b p*S.b (-p))):
    actualHistCurvatureK432 S p=actualHistRankOneK432 S p:=by
  classical
  have hg:∀i,S.Gmer p i≠0:=fun i=>div_ne_zero (hG i) hs
  have h01:=actualHistHentryMer432 S p 0 1 (by decide) hs hb ha hG hchain
  have h02:=actualHistHentryMer432 S p 0 2 (by decide) hs hb ha hG hchain
  have h03:=actualHistHentryMer432 S p 0 3 (by decide) hs hb ha hG hchain
  have h12:=actualHistHentryMer432 S p 1 2 (by decide) hs hb ha hG hchain
  have h13:=actualHistHentryMer432 S p 1 3 (by decide) hs hb ha hG hchain
  have h23:=actualHistHentryMer432 S p 2 3 (by decide) hs hb ha hG hchain
  change actualRegularHentry S p actualHistFace01_432=_ at h01
  change actualRegularHentry S p actualHistFace02_432=_ at h02
  change actualRegularHentry S p actualHistFace03_432=_ at h03
  change actualRegularHentry S p actualHistFace12_432=_ at h12
  change actualRegularHentry S p actualHistFace13_432=_ at h13
  change actualRegularHentry S p actualHistFace23_432=_ at h23
  have hrho:actualHistoryMerRho432 S p=
    histQ p 0*histQstar p 0/S.Gmer p 0+
    histQ p 1*histQstar p 1/S.Gmer p 1+
    histQ p 2*histQstar p 2/S.Gmer p 2+
    histQ p 3*histQstar p 3/S.Gmer p 3:=by
    simp [actualHistoryMerRho432,Fin.sum_univ_succ,add_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualHistCurvatureK432,actualHistRankOneK432,actualRegularHsymbol,
      Matrix.mul_apply,Matrix.diagonal_apply,histD1star,Matrix.transpose_apply,
      actualHistTwoUniv432,h01,h02,h03,h12,h13,h23] <;>
    simp [histD1,histQstar,actualHistFace01_432,actualHistFace02_432,
      actualHistFace03_432,actualHistFace12_432,actualHistFace13_432,
      actualHistFace23_432,Finset.sum_insert,Finset.sum_singleton,Finset.filter_insert] <;>
    rw [hrho] at hr ⊢ <;>
    field_simp [hg 0,hg 1,hg 2,hg 3,hr] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCurvatureKRankOne432
