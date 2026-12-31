import ActualFirstWindowDeterminantNumericalRole432
import OriginalActualSelectedCovarianceDerived851
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Same actual selected positive window and pair at fixed
physical color sign rotation. Exact finite matrix sign algebra
gives local trace invariant under actual pi-color covariance;
one directional odd first derivative vanishes on the common
analytic neighborhood, no global selector differentiation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
variable {G:Type}[Fintype G][DecidableEq G]

def actualFirstSignConj432 (s:G→ℝ)(A:Matrix G G ℝ):Matrix G G ℝ:=
  fun i j=>s i*A i j*s j

theorem actualFirstSignConjOne432 (s:G→ℝ)(hs:∀i,s i*s i=1):
    actualFirstSignConj432 s (1:Matrix G G ℝ)=1:=by
  ext i j
  by_cases h:i=j
  · subst j; simp [actualFirstSignConj432,Matrix.one_apply,hs]
  · simp [actualFirstSignConj432,Matrix.one_apply,h]

theorem actualFirstSignConjMul432 (s:G→ℝ)(hs:∀i,s i*s i=1)(A B:Matrix G G ℝ):
    actualFirstSignConj432 s A*actualFirstSignConj432 s B=
      actualFirstSignConj432 s (A*B):=by
  ext i j
  unfold actualFirstSignConj432
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _=(s k*s k)*(s i*(A i k*B k j)*s j):=by ring
    _=_:=by rw [hs,one_mul]

theorem actualFirstSignConjInverse432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(hA:IsUnit A.det):
    (actualFirstSignConj432 s A)⁻¹=actualFirstSignConj432 s A⁻¹:=by
  apply Matrix.inv_eq_right_inv
  rw [actualFirstSignConjMul432 s hs,Matrix.mul_nonsing_inv A hA,actualFirstSignConjOne432 s hs]

/-- The actual principal patch shift by uI commutes with global
color sign conjugation because all original inactive/active
indices and physical patch remain the same. -/
theorem actualFirstLocalGramSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i:G):
    actualLocalGram (actualFirstSignConj432 s A) O u i=
      actualFirstSignConj432 (fun q:O.patch i=>s q.val) (actualLocalGram A O u i):=by
  ext x y
  simp only [actualLocalGram,XuGap.ActualPrincipalGramSpectral851.actualWindow,
    Matrix.submatrix_apply,actualFirstSignConj432,NativeWindowRoster.embed,
    Function.Embedding.coeFn_mk,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h:x=y
  · subst y
    simp [Matrix.one_apply]
    calc
      _=s x.val*A x.val x.val*s x.val+u*(s x.val*s x.val):=by rw [hs,mul_one]
      _=_:=by ring
  · have hv:x.val≠y.val:=fun hh=>h (Subtype.ext hh)
    simp [Matrix.one_apply,h,hv]

/-- Same actual window diagonal inverse under the physical
global pi-color sign covariance, no moving trace root. -/
theorem actualFirstOwnWindowDiagonalSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)
    (u:ℝ)(hu:0≤u)(i:G):
    actualRtilde (actualFirstSignConj432 s A) O u i i=actualRtilde A O u i i:=by
  have hPos:=actualLocalGramPosDef A hA O u hu i
  have hUnit:IsUnit (actualLocalGram A O u i).det:=(Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  unfold actualRtilde
  rw [dif_pos (O.center i),dif_pos (O.center i),actualFirstLocalGramSign432 s hs,
    actualFirstSignConjInverse432 (fun q:O.patch i=>s q.val) (fun q=>hs q.val) _ hUnit]
  change s i*(actualLocalGram A O u i)⁻¹ (O.index i) (O.index i)*s i=_
  calc
    _=(s i*s i)*(actualLocalGram A O u i)⁻¹ (O.index i) (O.index i):=by ring
    _=_:=by rw [hs,one_mul]

/-- Local scalar pair uses the exact same physical own windows.
Global color sign conjugation leaves its rootwise inverse
integrand unchanged for all u>0; no fresh trace or law. -/
theorem actualFirstLocalPairColorSign432 (s:G→ℝ)(hs:∀i,s i*s i=1)
    (A Aflat:Matrix G G ℝ)(hA:A.PosDef)
    (O Oflat:NativeWindowRoster G)(i:G):
    actualFirstWindowPairedLocalLog432 (actualFirstSignConj432 s A) Aflat O Oflat i=
      actualFirstWindowPairedLocalLog432 A Aflat O Oflat i:=by
  unfold actualFirstWindowPairedLocalLog432
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  rw [actualFirstOwnWindowDiagonalSign432 s hs A hA O u (le_of_lt hu)]

open Filter Topology in
theorem actualFirstEvenLocalDerivativeZero432 (F:ℝ→ℝ)(v:ℝ)
    (he:F =ᶠ[𝓝 (0:ℝ)] fun t=>F (-t))(hd:HasDerivAt F v 0):v=0:=by
  have hneg:HasDerivAt (fun t:ℝ=>-t) (-1) 0:=by simpa using (hasDerivAt_id (0:ℝ)).neg
  have hrev:HasDerivAt (fun t=>F (-t)) (-v) 0:=by
    have h:=hd.comp_of_eq 0 hneg (by simp)
    simpa using h
  have hsame:HasDerivAt F (-v) 0:=hrev.congr_of_eventuallyEq he
  have h:=hd.unique hsame
  linarith

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstLocalPairColorSign432
#print axioms Step17Source.Occupied.Marked.actualFirstEvenLocalDerivativeZero432
