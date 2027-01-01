import OriginalActualSelectedMixedInverseExp432
import OriginalActualPhysicalWindowDefectJet432
import Mathlib.Tactic
/-! Literal all fixed-order exterior defect of the same original
selected window. All derivatives retain the same full selected Gram. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedWindowExterior432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedPhysicalRows432 OriginalActualOrderedInverseWords432
 OriginalActualSelectedMixedInverse432 OriginalActualPhysicalWindowJet432
variable {M:Type*} {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

def fullPrecisionJet (w:Windows I G)(F:List M→Rows G R)(u:ℝ)(l:List M):Matrix G G ℝ:=
  fun j k=>mixedGram w F l j k+if l=[] then u*(1:Matrix G G ℝ) j k else 0

def mixedWindowColumn (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(u:ℝ)
    (l:List M):Matrix G G ℝ:=
  fun j i=>if hj:j∈O.patch i then actualLocalInverseWords w F O u i l ⟨j,hj⟩ (O.index i) else 0

def mixedExteriorDefect (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(u:ℝ)
    (l:List M):Matrix G G ℝ:=
  fun j i=>(∑ k:G,splitSum (fun p q=>fullPrecisionJet w F u p j k*mixedWindowColumn w F O u q k i) (splitMarks l))-
    if l=[] then (1:Matrix G G ℝ) j i else 0

omit [Fintype G] in
theorem fullPrecisionJet_empty (w:Windows I G)(F:List M→Rows G R)(u:ℝ):
    fullPrecisionJet w F u []=fullSelectedGram w (F [])+u•(1:Matrix G G ℝ):=by
  ext j k
  simp only [fullPrecisionJet,actual_mixedGram_empty]
  rfl

omit [Fintype G] in
theorem fullPrecisionJet_curve (w:Windows I G)(F:List M→ℝ→Rows G R)(u s:ℝ)(a:M)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)(j k:G):
    HasDerivAt (fun t=>fullPrecisionJet w (fun p=>F p t) u l j k)
      (fullPrecisionJet w (fun p=>F p s) u (a::l) j k) s:=by
  unfold fullPrecisionJet
  simp only [List.cons_ne_nil,if_false,add_zero]
  exact (actual_mixedGram_curve w F l a s hL j k).add_const _

omit [Fintype G] in
theorem mixedWindowColumn_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(u:ℝ):
    mixedWindowColumn w F O u []=actualRtilde (fullSelectedGram w (F [])) O u:=by
  ext j i
  simp [mixedWindowColumn,actualRtilde,actual_local_inverse_word_empty]

omit [Fintype G] in
theorem mixedWindowColumn_curve (w:Windows I G)(F:List M→ℝ→Rows G R)
    (O:NativeWindowRoster G)(u s:ℝ)(hu:0≤u)(a:M)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(j i:G):
    HasDerivAt (fun t=>mixedWindowColumn w (fun p=>F p t) O u l j i)
      (mixedWindowColumn w (fun p=>F p s) O u (a::l) j i) s:=by
  by_cases hj:j∈O.patch i
  · simp only [mixedWindowColumn,dif_pos hj]
    exact actual_local_inverse_words_curve w F O u s hu i a l hL hpos ⟨j,hj⟩ (O.index i)
  · simp only [mixedWindowColumn,dif_neg hj]
    exact hasDerivAt_const s 0

theorem mixedExteriorDefect_empty (w:Windows I G)(F:List M→Rows G R)(O:NativeWindowRoster G)(u:ℝ):
    mixedExteriorDefect w F O u []=actualDefect (fullSelectedGram w (F [])) O u:=by
  ext j i
  simp [mixedExteriorDefect,splitMarks,splitSum,actualDefect,fullPrecisionJet_empty,mixedWindowColumn_empty,Matrix.mul_apply]

theorem mixedExteriorDefect_curve (w:Windows I G)(F:List M→ℝ→Rows G R)
    (O:NativeWindowRoster G)(u s:ℝ)(hu:0≤u)(a:M)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (a::p) s).L r x) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)(j i:G):
    HasDerivAt (fun t=>mixedExteriorDefect w (fun p=>F p t) O u l j i)
      (mixedExteriorDefect w (fun p=>F p s) O u (a::l) j i) s:=by
  unfold mixedExteriorDefect
  simp only [List.cons_ne_nil,if_false,sub_zero,splitMarks,splitSum_cons_mark]
  apply HasDerivAt.sub_const
  apply HasDerivAt.fun_sum
  intro k _
  exact splitSum_curve (fun p t=>fullPrecisionJet w (fun l=>F l t) u p j k)
    (fun p t=>mixedWindowColumn w (fun l=>F l t) O u p k i) a s (splitMarks l)
    (fun p _=>fullPrecisionJet_curve w F u s a p.1 hL j k)
    (fun p _=>mixedWindowColumn_curve w F O u s hu a p.2 hL hpos k i)

end XuGap.OriginalActualMixedWindowExterior432
#print axioms XuGap.OriginalActualMixedWindowExterior432.fullPrecisionJet_empty
#print axioms XuGap.OriginalActualMixedWindowExterior432.fullPrecisionJet_curve
#print axioms XuGap.OriginalActualMixedWindowExterior432.mixedWindowColumn_empty
#print axioms XuGap.OriginalActualMixedWindowExterior432.mixedWindowColumn_curve
#print axioms XuGap.OriginalActualMixedWindowExterior432.mixedExteriorDefect_empty
#print axioms XuGap.OriginalActualMixedWindowExterior432.mixedExteriorDefect_curve
