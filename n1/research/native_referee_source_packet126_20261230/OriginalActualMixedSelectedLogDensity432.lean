import OriginalActualMixedSelectedHeld432
import OriginalActualMixedHeldLogBell432
import Mathlib.Tactic
/-! The exact all-order determinant/quadratic/Haar Bell jet on the
literal original selected held Rows density. All C,m,Q,Z are the
same original selected covariance and fixed-J substitution. -/
noncomputable section
open Matrix Filter Topology
namespace XuGap.OriginalActualMixedSelectedLogDensity432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 ActualSelectedCovarianceDerived851 OriginalActualMixedSelectedHeld432
 OriginalActualMixedHeldLog432 OriginalActualMixedHeldLogBell432
 OriginalActualHeldMixedBell432 OriginalActualHeldHaarScore432
 OriginalActualHeldInverseQuadraticScore432 OriginalActualHeldCoordinateScoreBinding432
variable {M:Type*}{I G R H:Type}[Fintype G][DecidableEq G][Fintype R]
 [Fintype I][DecidableEq I][Fintype H]

def actualSelectedLogJets (α:ℂ)(w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→ℝ→I→ℝ)(z0:I→ℝ)(j:H→List M→ℝ→ℝ):List M→ℝ→ℂ:=
  fullLogJets α (fun p s=>selectedCovMixed w (fun q=>F q s) O p)
    (fun p s=>selectedHeldInverseMixed w (fun q=>F q s) O p)
    (fun p s=>selectedHeldZMixed w (fun q=>F q s) O J g (fun q=>a q s) z0 p) j

def actualSelectedDensityJet (κ α:ℂ)(w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→ℝ→I→ℝ)(z0:I→ℝ)(j:H→List M→ℝ→ℝ)(l:List M)(s:ℝ):ℂ:=
  κ*Complex.exp (actualSelectedLogJets α w F O J g a z0 j [] s)*
    blockSum (fun p=>actualSelectedLogJets α w F O J g a z0 j p s) (partitions l)

theorem actualSelectedDensityJet_empty (κ α:ℂ)(w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (J:Finset I)(g:ℝ)(a:List M→ℝ→I→ℝ)(z0:I→ℝ)(j:H→List M→ℝ→ℝ)(s:ℝ):
    actualSelectedDensityJet κ α w F O J g a z0 j [] s=
      fullHeldDensity κ α (fun t=>w.cov (F [] t)) (fun t=>(w.cov (F [] t))⁻¹)
        (heldZ J g (a []) (fun t=>w.mean (F [] t)) z0) (fun h=>j h []) s:=by
  unfold actualSelectedDensityJet actualSelectedLogJets
  simp only [partitions,blockSum,blockTerm,List.map_cons,List.map_nil,List.prod_nil,List.sum_cons,List.sum_nil,add_zero,mul_one]
  rw [fullLogJets, dif_pos rfl]
  rw [fullHeldLog,heldLogDensity]
  rw [selectedCovMixed_empty w (fun q=>F q s) O hO,
    selectedHeldInverseMixed_empty w (fun q=>F q s) O hO,
    selectedHeldZMixed_empty w (fun q=>F q s) O hO]
  rw [fullHeldDensity,heldDensity,heldLogDensity]
  rw [Complex.exp_add,mul_assoc]
  rfl

theorem actualSelectedDensityJet_curve (κ α:ℂ)(w:Windows I G)(F:List M→ℝ→Rows G R)(O:NativeWindowRoster G)
    (J:Finset I)(g:ℝ)(a:List M→ℝ→I→ℝ)(z0:I→ℝ)(j:H→List M→ℝ→ℝ)
    (b:M)(s:ℝ)(l:List M)
    (hL:∀p r x,HasDerivAt (fun t=>(F p t).L r x) ((F (b::p) s).L r x) s)
    (hf:∀p r,HasDerivAt (fun t=>(F p t).f r) ((F (b::p) s).f r) s)
    (hpos:∀ᶠt in 𝓝 s,(fullSelectedGram w (F [] t)).PosDef)
    (hC:∀ᶠt in 𝓝 s,(selectedCovMixed w (fun p=>F p t) O []).PosDef)
    (ha:∀p i,i∈J→HasDerivAt (fun t=>a p t i) (a (b::p) s i) s)
    (hJ:∀h p,HasDerivAt (j h p) (j h (b::p) s) s)
    (hJpos:∀h,0<j h [] s):
    HasDerivAt (actualSelectedDensityJet κ α w F O J g a z0 j l)
      (actualSelectedDensityJet κ α w F O J g a z0 j (b::l) s) s:=by
  let C:=fun p t=>selectedCovMixed w (fun q=>F q t) O p
  let Q:=fun p t=>selectedHeldInverseMixed w (fun q=>F q t) O p
  let Z:=fun p t=>selectedHeldZMixed w (fun q=>F q t) O J g (fun q=>a q t) z0 p
  have hc:∀p i k,HasDerivAt (fun t=>C p t i k) (C (b::p) s i k) s:=
    fun p=>selectedCovMixed_curve w F O b s p hL hpos
  have hq:∀p i k,HasDerivAt (fun t=>Q p t i k) (Q (b::p) s i k) s:=
    fun p=>selectedHeldInverseMixed_curve w F O b s p hL hpos hC
  have hz:∀p i,HasDerivAt (fun t=>Z p t i) (Z (b::p) s i) s:=
    fun p=>selectedHeldZMixed_curve w F O J g a z0 b s p hL hf hpos ha
  have hunit:IsUnit (C [] s).det:=(Matrix.isUnit_iff_isUnit_det _).mp hC.self_of_nhds.isUnit
  have hqe:Q [] s=(C [] s)⁻¹:=by
    simp [Q,C,selectedHeldInverseMixed,OriginalActualOrderedInverseWords432.inverseWords,
      OriginalActualOrderedInverseWords432.wordSum,OriginalActualOrderedInverseWords432.signed,
      OriginalActualOrderedInverseWords432.evalWord,OriginalActualOrderedInverseWords432.evalPiece]
  have hinv:C [] s*Q [] s=1:=by rw [hqe];exact Matrix.mul_nonsing_inv _ hunit
  exact actual_full_mixed_held_density κ α C Q Z j b s l hc hq hz hJ hJpos hinv hunit.ne_zero

end XuGap.OriginalActualMixedSelectedLogDensity432
#print axioms XuGap.OriginalActualMixedSelectedLogDensity432.actualSelectedDensityJet_empty
#print axioms XuGap.OriginalActualMixedSelectedLogDensity432.actualSelectedDensityJet_curve
