import OriginalActualOrderedInverseWords432
import OriginalActualMixedPhysicalRows432
import Mathlib.Tactic
/-! Literal principal-window all-order inverse jet. Under the genuine
same ordered affine row derivatives, no independent precision or
inverse jets are given. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualSelectedMixedInverse432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRows432 OriginalActualOrderedInverseWords432
 OriginalActualPhysicalWindowJet432
variable {M:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

def actualLocalPrecisionJet (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(i:G)(l:List M):Matrix (O.patch i) (O.patch i) ℝ:=
  fun x y=>mixedGram w F l x.val y.val+
    if l=[] then u*(1:Matrix G G ℝ) x.val y.val else 0

omit [Fintype G] in
theorem actual_local_jet_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(i:G):
    actualLocalPrecisionJet w F O u i []=actualLocalGram (fullSelectedGram w (F [])) O u i:=by
  ext x y
  simp only [actualLocalPrecisionJet,actual_mixedGram_empty]
  rfl

omit [Fintype G] in
theorem actual_local_mixed_precision_curve (w:Windows I G)(F:List M→ℝ→Rows G R)
    (O:NativeWindowRoster G)(u s:ℝ)(i:G)(a:M)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (x y:O.patch i):
    HasDerivAt (fun t=>actualLocalPrecisionJet w (fun p=>F p t) O u i l x y)
      (actualLocalPrecisionJet w (fun p=>F p s) O u i (a::l) x y) s:=by
  unfold actualLocalPrecisionJet
  simp only [List.cons_ne_nil,if_false,add_zero]
  exact (actual_mixedGram_curve w F l a s hL x.val y.val).add_const _

def actualLocalInverseWords (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(i:G)(l:List M):Matrix (O.patch i) (O.patch i) ℝ:=
  wordSum (actualLocalPrecisionJet w F O u i) ((actualLocalGram (fullSelectedGram w (F [])) O u i)⁻¹)
    (inverseWords l)

omit [Fintype G] in
theorem actual_local_inverse_word_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)
    (u:ℝ)(i:G):
    actualLocalInverseWords w F O u i []=(actualLocalGram (fullSelectedGram w (F [])) O u i)⁻¹:=by
  simp [actualLocalInverseWords,inverseWords,wordSum,signed,evalWord,evalPiece]

omit [Fintype G] in
theorem actual_local_inverse_words_curve (w:Windows I G)(F:List M→ℝ→Rows G R)
    (O:NativeWindowRoster G)(u s:ℝ)(hu:0≤u)(i:G)(a:M)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(x y:O.patch i):
    HasDerivAt (fun t=>actualLocalInverseWords w (fun p=>F p t) O u i l x y)
      (actualLocalInverseWords w (fun p=>F p s) O u i (a::l) x y) s:=by
  let A:=fun t=>fullSelectedGram w (F [] t)
  let D:=mixedGram w (fun p=>F p s) [a]
  let Q:=fun t=>(actualLocalGram (A t) O u i)⁻¹
  have hA:∀j k,HasDerivAt (fun t=>A t j k) (D j k) s:=by
    intro j k
    simpa only [A,D,actual_mixedGram_empty] using actual_mixedGram_curve w F [] a s hL j k
  have hQ:∀j k:O.patch i,HasDerivAt (fun t=>Q t j k)
      (-(Q s*actualLocalPrecisionJet w (fun p=>F p s) O u i [a]*Q s) j k) s:=by
    intro j k
    have h:=actual_window_inverse_curve A D O u s hu hA hpos i j k
    have he:actualLocalPrecisionJet w (fun p=>F p s) O u i [a]=D.submatrix (O.embed i) (O.embed i):=by
      ext j k
      simp [actualLocalPrecisionJet,D,NativeWindowRoster.embed]
    rw [he]
    exact h
  exact actual_repeated_inverse_curve (fun p t=>actualLocalPrecisionJet w (fun l=>F l t) O u i p)
    Q a s l (fun p=>actual_local_mixed_precision_curve w F O u s i a p hL) hQ x y

end XuGap.OriginalActualSelectedMixedInverse432
#print axioms XuGap.OriginalActualSelectedMixedInverse432.actual_local_jet_empty
#print axioms XuGap.OriginalActualSelectedMixedInverse432.actual_local_mixed_precision_curve
#print axioms XuGap.OriginalActualSelectedMixedInverse432.actual_local_inverse_word_empty
#print axioms XuGap.OriginalActualSelectedMixedInverse432.actual_local_inverse_words_curve
