import OriginalActualMixedCovarianceRare432
import Mathlib.Tactic
/-! Actual full inverse mixed symmetry, and retention of the same rare
window defect in the genuine mixed covariance correction. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualMixedCovarianceSym432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualMixedWindowExterior432 OriginalActualMixedMeanRare432 OriginalActualMixedProducts432
 OriginalActualMixedCovarianceRare432
variable {M X:Type*}{I G R:Type}[Fintype G][DecidableEq G][Fintype R]

theorem actual_full_inverse_mixed_symmetric
    (w:Windows I G)(F:List M→X→Rows G R)(S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)(l:List M)(x:X)(hx:x∈S):
    (fullInverseMixed w (fun p=>F p x) l)ᵀ=fullInverseMixed w (fun p=>F p x) l:=by
  induction l generalizing x with
  | nil=>
    rw [fullInverseMixed_empty]
    have h:((fullSelectedGram w (F [] x))⁻¹).IsHermitian:=(hpos x hx).inv.1
    ext i j
    have hh:=congrArg (fun A:Matrix G G ℝ=>A i j) h
    simpa [Matrix.conjTranspose_apply] using hh
  | cons a l ih=>
    ext i j
    let FF:=fun p t=>F p (curve a x t)
    have hL':∀p r k,HasDerivAt (fun t=>(FF p t).L r k) ((FF (a::p) 0).L r k) 0:=by
      intro p r k
      simpa [FF,hzero a x] using hL a p x hx r k
    have hp:∀ᶠt in 𝓝 0,(fullSelectedGram w (FF [] t)).PosDef:=
      (hstay a x hx).mono fun t ht=>hpos _ ht
    have hLeft:=fullInverseMixed_curve w FF a 0 l hL' hp j i
    have hRight:=fullInverseMixed_curve w FF a 0 l hL' hp i j
    have he:(fun t=>fullInverseMixed w (fun p=>FF p t) l j i)=ᶠ[𝓝 0]
        (fun t=>fullInverseMixed w (fun p=>FF p t) l i j):=
      (hstay a x hx).mono fun t ht=>congrArg (fun A:Matrix G G ℝ=>A i j) (ih (curve a x t) ht)
    simpa [FF,hzero a x] using hLeft.unique (hRight.congr_of_eventuallyEq he)

theorem actual_mixed_covariance_rare_identity
    (w:Windows I G)(F:List M→X→Rows G R)(O:NativeWindowRoster G)
    (S:Set X)(curve:M→X→ℝ→X)
    (hzero:∀a x,curve a x 0=x)(hstay:∀a x,x∈S→∀ᶠs in 𝓝 0,curve a x s∈S)
    (hpos:∀x∈S,(fullSelectedGram w (F [] x)).PosDef)
    (hL:∀a p x,x∈S→∀r j,HasDerivAt (fun t=>(F p (curve a x t)).L r j)
      ((F (a::p) x).L r j) 0)(l:List M)(x:X)(hx:x∈S):
    mixedCov w (fun p=>F p x) O l-fullInverseMixed w (fun p=>F p x) l=
      (1/2:ℝ)•(mixedMatProd (fullInverseMixed w (fun p=>F p x))
        (mixedExteriorDefect w (fun p=>F p x) O 0) l+
        (mixedMatProd (fullInverseMixed w (fun p=>F p x))
        (mixedExteriorDefect w (fun p=>F p x) O 0) l)ᵀ):=by
  let Q:=fullInverseMixed w (fun p=>F p x) l
  let R':=mixedWindowColumn w (fun p=>F p x) O 0 l
  let H:=mixedMatProd (fullInverseMixed w (fun p=>F p x)) (mixedExteriorDefect w (fun p=>F p x) O 0) l
  have he:R'-Q=H:=actual_mixed_window_error_identity w F O S curve hzero hstay hpos hL l x hx
  have hs:Qᵀ=Q:=actual_full_inverse_mixed_symmetric w F S curve hzero hstay hpos hL l x hx
  have he':R'=H+Q:=sub_eq_iff_eq_add.mp he
  change (1/2:ℝ)•(R'+R'ᵀ)-Q=(1/2:ℝ)•(H+Hᵀ)
  rw [he',Matrix.transpose_add,hs]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Matrix.transpose_apply,smul_eq_mul]
  ring

end XuGap.OriginalActualMixedCovarianceSym432
#print axioms XuGap.OriginalActualMixedCovarianceSym432.actual_full_inverse_mixed_symmetric
#print axioms XuGap.OriginalActualMixedCovarianceSym432.actual_mixed_covariance_rare_identity
