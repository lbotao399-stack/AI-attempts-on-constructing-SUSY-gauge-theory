import OriginalActualMixedCovarianceSym432
import OriginalActualRowsHeldDensity432
import OriginalActualSelectedCovarianceDerived851
import Mathlib.Tactic
/-! Complete mixed derivatives of the literal selected held covariance,
its exact inverse, the same selected mean and fixed held substitution.
No independent marginal precision or moved unheld coordinate. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedSelectedHeld432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851 ActualSelectedWindowMean851
 OriginalActualMixedPhysicalRows432 OriginalActualMixedCovarianceRare432 OriginalActualMixedCovarianceSym432
 OriginalActualMixedMeanRare432 OriginalActualOrderedInverseWords432 OriginalActualHeldDerivedInverse432
 OriginalActualHeldCoordinateScoreBinding432 ActualSelectedCovarianceDerived851
 ActualPrincipalPathPower851 ActualRowColQuadratic851
variable {M:Type*}{I G R:Type} [Fintype G] [DecidableEq G] [Fintype R] [Fintype I] [DecidableEq I]

def selectedCovMixed (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):Matrix I I ℝ:=
  (mixedCov w F O l).submatrix w.loc w.loc

def selectedMeanMixed (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):I→ℝ:=
  fun i=>mixedMean w F O l (w.loc i)

def selectedHeldInverseMixed (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(l:List M):Matrix I I ℝ:=
  wordSum (selectedCovMixed w F O) ((selectedCovMixed w F O [])⁻¹) (inverseWords l)

def selectedHeldZMixed (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z0:I→ℝ)(l:List M):I→ℝ:=
  fun i=>if i∈J then (a l i-selectedMeanMixed w F O l i)/g else if l=[] then z0 i else 0

omit [Fintype I] [DecidableEq I] [Fintype G] in
theorem selectedCovMixed_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i):
    selectedCovMixed w F O []=w.cov (F []):=by
  rw [selectedCovMixed,mixedCov_empty,actualSelectedCovSubmatrix w (F []) O hO]

omit [Fintype I] [DecidableEq I] in
theorem selectedMeanMixed_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i):
    selectedMeanMixed w F O []=w.mean (F []):=by
  funext i
  rw [selectedMeanMixed,mixedMean_empty]
  exact (actualOriginalSelectedMean w (F []) O hO i).symm

omit [Fintype G] in
theorem selectedHeldInverseMixed_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i):
    selectedHeldInverseMixed w F O []=(w.cov (F []))⁻¹:=by
  simp [selectedHeldInverseMixed,selectedCovMixed_empty w F O hO,inverseWords,wordSum,signed,evalWord,evalPiece]

omit [Fintype I] in
theorem selectedHeldZMixed_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (J:Finset I)(g:ℝ)(a:List M→I→ℝ)(z0:I→ℝ):
    selectedHeldZMixed w F O J g a z0 []=
      heldZ J g (fun _=>a []) (fun _=>w.mean (F [])) z0 0:=by
  funext i
  simp [selectedHeldZMixed,selectedMeanMixed_empty w F O hO,heldZ]

omit [Fintype I] [DecidableEq I] [Fintype G] in
theorem selectedCovMixed_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(i j:I):
    HasDerivAt (fun t=>selectedCovMixed w (fun p=>F p t) O l i j)
      (selectedCovMixed w (fun p=>F p s) O (a::l) i j) s:=
  mixedCov_curve w F O a s l hL hpos (w.loc i) (w.loc j)

omit [Fintype I] [DecidableEq I] in
theorem selectedMeanMixed_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hf:∀p r,HasDerivAt (fun t=>(F p t).f r) ((F (a::p) s).f r) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(i:I):
    HasDerivAt (fun t=>selectedMeanMixed w (fun p=>F p t) O l i)
      (selectedMeanMixed w (fun p=>F p s) O (a::l) i) s:=
  mixedMean_curve w F O a s l hL hf hpos (w.loc i)

omit [Fintype G] in
theorem selectedHeldInverseMixed_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (a:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)
    (hC:∀ᶠt in 𝓝 s,(selectedCovMixed w (fun p=>F p t) O []).PosDef)(i j:I):
    HasDerivAt (fun t=>selectedHeldInverseMixed w (fun p=>F p t) O l i j)
      (selectedHeldInverseMixed w (fun p=>F p s) O (a::l) i j) s:=by
  let A:=fun p t=>selectedCovMixed w (fun k=>F k t) O p
  let C:=A []
  let Q:=fun t=>(C t)⁻¹
  have hA:∀p i j,HasDerivAt (fun t=>A p t i j) (A (a::p) s i j) s:=
    fun p=>selectedCovMixed_curve w F O a s p hL hpos
  have hunit:IsUnit (C s).det:=(Matrix.isUnit_iff_isUnit_det _).mp hC.self_of_nhds.isUnit
  have hQ:∀i j,HasDerivAt (fun t=>Q t i j) ((-(Q s*A [a] s*Q s)) i j) s:=by
    intro i j
    exact actual_inverse_entry_from_covariance (hA []) (Matrix.mul_nonsing_inv _ hunit) (Matrix.nonsing_inv_mul _ hunit)
      (hC.mono fun t ht=>Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit)) i j
  exact actual_repeated_inverse_curve A Q a s l hA hQ i j

omit [Fintype I] in
theorem selectedHeldZMixed_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→ℝ→I→ℝ)(z0:I→ℝ)(b:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (b::p) s).L r x) s)
    (hf:∀p r,HasDerivAt (fun t=>(F p t).f r) ((F (b::p) s).f r) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)
    (ha:∀p i,i∈J→HasDerivAt (fun t=>a p t i) (a (b::p) s i) s)(i:I):
    HasDerivAt (fun t=>selectedHeldZMixed w (fun p=>F p t) O J g (fun p=>a p t) z0 l i)
      (selectedHeldZMixed w (fun p=>F p s) O J g (fun p=>a p s) z0 (b::l) i) s:=by
  by_cases hi:i∈J
  · simp only [selectedHeldZMixed,if_pos hi]
    exact ((ha l i hi).sub (selectedMeanMixed_curve w F O b s l hL hf hpos i)).div_const g
  · by_cases hl:l=[]
    · simpa [selectedHeldZMixed,hi,hl] using hasDerivAt_const s (z0 i)
    · simpa [selectedHeldZMixed,hi,hl] using hasDerivAt_const s (0:ℝ)

/-- The selected held inverse starts at the actual selected covariance floor,
obtained from the physical principal windows and full Gram. -/
theorem selectedCovMixed_posDef_actual (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (m U K ε:ℝ)(hm:0<m)(hU:m<U)(hK:0≤K)(hε:0≤ε)
    (hL:(fullSelectedGram w (F [])-m•(1:Matrix G G ℝ)).PosSemidef)
    (hA:(U•(1:Matrix G G ℝ)-fullSelectedGram w (F [])).PosSemidef)
    (hR:rowCap (fullSelectedGram w (F []))⁻¹ K)
    (hC:colCap (fullSelectedGram w (F []))⁻¹ K)
    (hER:rowCap (actualDefect (fullSelectedGram w (F [])) O 0) ε)
    (hEC:colCap (actualDefect (fullSelectedGram w (F [])) O 0) ε)
    (hsmall:K*ε≤1/(2*U)):
    (selectedCovMixed w F O []).PosDef:=by
  rw [selectedCovMixed_empty w F O hO]
  exact (actualOriginalCovarianceDerived w (F []) O hO m U K ε 1 hm hU hK hε (by norm_num)
    hL hA hR hC hER hEC hsmall).1

end XuGap.OriginalActualMixedSelectedHeld432
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedCovMixed_empty
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedMeanMixed_empty
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedHeldInverseMixed_empty
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedHeldZMixed_empty
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedCovMixed_curve
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedMeanMixed_curve
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedHeldInverseMixed_curve
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedHeldZMixed_curve
#print axioms XuGap.OriginalActualMixedSelectedHeld432.selectedCovMixed_posDef_actual
