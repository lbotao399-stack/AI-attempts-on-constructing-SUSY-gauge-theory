import ActualOldNativePhysicalWindowResidualUnified432
import OriginalActualHeldDerivedInverse432
import OriginalActualSelectedWeightedCovariance432
import Mathlib.Tactic
/-! Exact derivative of the actual (10.18) same-window column, not
a derivative of independent chosen comparison rows. The true window
is fixed on the physical held branch. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowJet432
open ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851
open OriginalActualHeldDerivedInverse432
variable {G:Type} [Fintype G] [DecidableEq G]

def actualLocalJet (A A':Matrix G G ℝ) (O:NativeWindowRoster G) (u:ℝ) (i:G):
    Matrix (O.patch i) (O.patch i) ℝ:=
  -((actualLocalGram A O u i)⁻¹ * A'.submatrix (O.embed i) (O.embed i) *
    (actualLocalGram A O u i)⁻¹)

def actualRtildeJet (A A':Matrix G G ℝ) (O:NativeWindowRoster G) (u:ℝ):Matrix G G ℝ:=
  fun j i=>if hj:j∈O.patch i then actualLocalJet A A' O u i ⟨j,hj⟩ (O.index i) else 0

def actualSymCovarianceJet (A A':Matrix G G ℝ) (O:NativeWindowRoster G):Matrix G G ℝ:=
  (1/2:ℝ) • (actualRtildeJet A A' O 0+(actualRtildeJet A A' O 0)ᵀ)

omit [Fintype G] in
theorem actual_local_gram_curve (A:ℝ→Matrix G G ℝ) (A':Matrix G G ℝ)
    (O:NativeWindowRoster G) (u x:ℝ)
    (hA:∀ j k,HasDerivAt (fun t=>A t j k) (A' j k) x) (i:G) (j k:O.patch i):
    HasDerivAt (fun t=>actualLocalGram (A t) O u i j k)
      (A'.submatrix (O.embed i) (O.embed i) j k) x:=by
  change HasDerivAt (fun t=>A t j.val k.val+u*(1:Matrix G G ℝ) j.val k.val)
    (A' j.val k.val) x
  exact (hA j.val k.val).add_const _

omit [Fintype G] in
theorem actual_window_inverse_curve (A:ℝ→Matrix G G ℝ) (A':Matrix G G ℝ)
    (O:NativeWindowRoster G) (u x:ℝ) (hu:0≤u)
    (hA:∀ j k,HasDerivAt (fun t=>A t j k) (A' j k) x)
    (hpos:∀ᶠ t in 𝓝 x,(A t).PosDef) (i:G) (j k:O.patch i):
    HasDerivAt (fun t=>(actualLocalGram (A t) O u i)⁻¹ j k)
      (actualLocalJet (A x) A' O u i j k) x:=by
  let C:=fun t=>actualLocalGram (A t) O u i
  let Q:=fun t=>(C t)⁻¹
  have hp:(C x).PosDef:=actualLocalGramPosDef _ hpos.self_of_nhds O u hu i
  have hunit:IsUnit (C x).det:=(Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have hCQ:C x*Q x=1:=Matrix.mul_nonsing_inv _ hunit
  have hQC:Q x*C x=1:=Matrix.nonsing_inv_mul _ hunit
  have he:∀ᶠ t in 𝓝 x,C t*Q t=1:=hpos.mono fun t ht=>
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (actualLocalGramPosDef _ ht O u hu i).isUnit)
  exact actual_inverse_entry_from_covariance (actual_local_gram_curve A A' O u x hA i)
    hCQ hQC he j k

omit [Fintype G] in
theorem actual_window_column_curve (A:ℝ→Matrix G G ℝ) (A':Matrix G G ℝ)
    (O:NativeWindowRoster G) (u x:ℝ) (hu:0≤u)
    (hA:∀ j k,HasDerivAt (fun t=>A t j k) (A' j k) x)
    (hpos:∀ᶠ t in 𝓝 x,(A t).PosDef) (i j:G):
    HasDerivAt (fun t=>actualRtilde (A t) O u j i)
      (actualRtildeJet (A x) A' O u j i) x:=by
  by_cases hj:j∈O.patch i
  · simp only [actualRtilde,actualRtildeJet,dif_pos hj]
    exact actual_window_inverse_curve A A' O u x hu hA hpos i ⟨j,hj⟩ (O.index i)
  · simp only [actualRtilde,actualRtildeJet,dif_neg hj]
    exact hasDerivAt_const x 0

omit [Fintype G] in
theorem actual_window_covariance_curve (A:ℝ→Matrix G G ℝ) (A':Matrix G G ℝ)
    (O:NativeWindowRoster G) (x:ℝ)
    (hA:∀ j k,HasDerivAt (fun t=>A t j k) (A' j k) x)
    (hpos:∀ᶠ t in 𝓝 x,(A t).PosDef) (i j:G):
    HasDerivAt (fun t=>actualSymCovariance (A t) O i j)
      (actualSymCovarianceJet (A x) A' O i j) x:=by
  change HasDerivAt (fun t=>(1/2:ℝ)*(actualRtilde (A t) O 0 i j+actualRtilde (A t) O 0 j i))
    ((1/2:ℝ)*(actualRtildeJet (A x) A' O 0 i j+actualRtildeJet (A x) A' O 0 j i)) x
  exact ((actual_window_column_curve A A' O 0 x (by norm_num) hA hpos j i).add
    (actual_window_column_curve A A' O 0 x (by norm_num) hA hpos i j)).const_mul _

end XuGap.OriginalActualPhysicalWindowJet432
#print axioms XuGap.OriginalActualPhysicalWindowJet432.actual_local_gram_curve
#print axioms XuGap.OriginalActualPhysicalWindowJet432.actual_window_inverse_curve
#print axioms XuGap.OriginalActualPhysicalWindowJet432.actual_window_column_curve
#print axioms XuGap.OriginalActualPhysicalWindowJet432.actual_window_covariance_curve
