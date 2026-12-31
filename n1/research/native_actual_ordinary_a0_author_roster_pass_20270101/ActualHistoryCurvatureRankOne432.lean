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

private theorem actualHistD1CoeffPairLocal432 (I:HistFace 2)(a b j k:Fin 4)
    (hI:I.val={a,b})(hab:a<b):
    actualHistD1Coeff432 I j k =
      (if j=b ∧ k=a then 1 else if j=a ∧ k=b then -1 else 0):=by
  revert I a b j k
  decide

private theorem actualHistD1PairLocal432 (p:HistMomentum)(I:HistFace 2)(a b j:Fin 4)
    (hI:I.val={a,b})(hab:a<b):
    histD1 p I j=if j=b then histQ p a else if j=a then -histQ p b else 0:=by
  classical
  rw [actualHistD1CoeffRead432]
  simp_rw [actualHistD1CoeffPairLocal432 I a b j _ hI hab]
  by_cases hjb:j=b
  · simp [hjb,hab.ne.symm]
  · by_cases hja:j=a
    · simp [hjb,hja,hab.ne]
    · simp [hjb,hja,hab.ne]

private theorem actualHistSixFaceSumLocal432 (f:HistFace 2→ℂ):
    (∑I:HistFace 2,f I)=
      f actualHistFace01_432+f actualHistFace02_432+f actualHistFace03_432+
      f actualHistFace12_432+f actualHistFace13_432+f actualHistFace23_432:=by
  classical
  rw [actualHistTwoUniv432]
  rw [Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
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
  have r01 (q:HistMomentum) (j:Fin 4):histD1 q actualHistFace01_432 j=
      if j=1 then histQ q 0 else if j=0 then -histQ q 1 else 0:=
    actualHistD1PairLocal432 q _ 0 1 j rfl (by decide)
  have r02 (q:HistMomentum) (j:Fin 4):histD1 q actualHistFace02_432 j=
      if j=2 then histQ q 0 else if j=0 then -histQ q 2 else 0:=
    actualHistD1PairLocal432 q _ 0 2 j rfl (by decide)
  have r03 (q:HistMomentum) (j:Fin 4):histD1 q actualHistFace03_432 j=
      if j=3 then histQ q 0 else if j=0 then -histQ q 3 else 0:=
    actualHistD1PairLocal432 q _ 0 3 j rfl (by decide)
  have r12 (q:HistMomentum) (j:Fin 4):histD1 q actualHistFace12_432 j=
      if j=2 then histQ q 1 else if j=1 then -histQ q 2 else 0:=
    actualHistD1PairLocal432 q _ 1 2 j rfl (by decide)
  have r13 (q:HistMomentum) (j:Fin 4):histD1 q actualHistFace13_432 j=
      if j=3 then histQ q 1 else if j=1 then -histQ q 3 else 0:=
    actualHistD1PairLocal432 q _ 1 3 j rfl (by decide)
  have r23 (q:HistMomentum) (j:Fin 4):histD1 q actualHistFace23_432 j=
      if j=3 then histQ q 2 else if j=2 then -histQ q 3 else 0:=
    actualHistD1PairLocal432 q _ 2 3 j rfl (by decide)
  have hrentry (i j:Fin 4):actualHistCurvatureK432 S p i j=
      ∑I:HistFace 2,histD1 (-p) I i*actualRegularHentry S p I*histD1 p I j:=by
    unfold actualHistCurvatureK432
    rw [Matrix.mul_apply]
    simp only [actualRegularHsymbol,Matrix.mul_diagonal,histD1star,Matrix.transpose_apply]
  simp only [histQstar] at hrho
  ext i j
  rw [hrentry,actualHistSixFaceSumLocal432]
  simp only [actualHistRankOneK432,r01,r02,r03,r12,r13,r23,h01,h02,h03,h12,h13,h23,histQstar]
  fin_cases i <;> fin_cases j <;> simp <;>
    field_simp [hg 0,hg 1,hg 2,hg 3,hr] <;>
    try ring <;> rw [hrho] <;> field_simp [hg 0,hg 1,hg 2,hg 3] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistCurvatureKRankOne432
