import OriginalActualPhysicalWindowRootScore432
import OriginalActualSelectedWindowMean851
import Mathlib.Tactic
/-! Actual mean −Rtildeᵀ j, and its held-curve derivative and
true finite originating window price. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowMeanJet432
open OriginalActualPhysicalWindowJet432 OriginalActualPhysicalWindowJetPrice432
open ActualPhysicalWindowResidual851 ActualSelectedWindowMean851
variable {G:Type} [Fintype G] [DecidableEq G]

def actualMeanJet (A A':Matrix G G ℝ) (O:NativeWindowRoster G) (j j':G→ℝ) (i:G):ℝ:=
  -∑ p:G,(actualRtildeJet A A' O 0 p i*j p+actualRtilde A O 0 p i*j' p)

theorem actual_mean_curve (A:ℝ→Matrix G G ℝ) (A':Matrix G G ℝ)
    (src:ℝ→G→ℝ) (src':G→ℝ) (O:NativeWindowRoster G) (x:ℝ)
    (hA:∀ p q,HasDerivAt (fun t=>A t p q) (A' p q) x)
    (hsrc:∀ p,HasDerivAt (fun t=>src t p) (src' p) x)
    (hpos:∀ᶠ t in 𝓝 x,(A t).PosDef) (i:G):
    HasDerivAt (fun t=>actualFullMean (A t) O (src t) i)
      (actualMeanJet (A x) A' O (src x) src' i) x:=by
  simp only [actualFullMean,Matrix.mulVec,dotProduct,Matrix.neg_apply,Matrix.transpose_apply,neg_mul,←Finset.sum_neg_distrib,actualMeanJet]
  exact HasDerivAt.fun_sum fun p _=>
    ((actual_window_column_curve A A' O 0 x (by norm_num) hA hpos i p).mul (hsrc p)).neg

theorem actual_mean_jet_restrict (A A':Matrix G G ℝ) (O:NativeWindowRoster G)
    (j j':G→ℝ) (i:G):
    actualMeanJet A A' O j j' i=
      -∑ p∈O.patch i,(actualRtildeJet A A' O 0 p i*j p+actualRtilde A O 0 p i*j' p):=by
  unfold actualMeanJet
  congr 1
  exact (Finset.sum_subset (Finset.subset_univ _) (fun p _ hp=>by
    rw [actualRtildeJet,dif_neg hp,actualExteriorColumn A O 0 i p hp,zero_mul,zero_mul,add_zero])).symm

theorem actual_mean_jet_price (A A':Matrix G G ℝ) (O:NativeWindowRoster G)
    (j j':G→ℝ) (i:G) (K D W J J':ℝ)
    (hK:0≤K) (hD:0≤D) (hW:0≤W) (hJ:0≤J) (hJ':0≤J')
    (hcard:(Fintype.card (O.patch i):ℝ)≤W)
    (hR:∀ p q:O.patch i,|(actualLocalGram A O 0 i)⁻¹ p q|≤K)
    (hA:∀ p q:O.patch i,|A' p.val q.val|≤D)
    (hj:∀ p∈O.patch i,|j p|≤J) (hj':∀ p∈O.patch i,|j' p|≤J'):
    |actualMeanJet A A' O j j' i|≤W*(W^2*K^2*D*J+K*J'):=by
  rw [actual_mean_jet_restrict,abs_neg]
  have hp:∀ p∈O.patch i,|actualRtildeJet A A' O 0 p i*j p+actualRtilde A O 0 p i*j' p|≤
      W^2*K^2*D*J+K*J':=by
    intro p hp
    have h1:=actual_window_column_jet_price A A' O 0 i p K D W hK hD hW hcard hR hA
    have h2:|actualRtilde A O 0 p i|≤K:=by
      rw [actualRtilde,dif_pos hp]
      exact hR ⟨p,hp⟩ (O.index i)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add
      (mul_le_mul h1 (hj p hp) (abs_nonneg _) (by positivity))
      (mul_le_mul h2 (hj' p hp) (abs_nonneg _) hK)
  calc
    _≤∑ p∈O.patch i,|actualRtildeJet A A' O 0 p i*j p+actualRtilde A O 0 p i*j' p|:=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _p∈O.patch i,(W^2*K^2*D*J+K*J'):=Finset.sum_le_sum hp
    _= (Fintype.card (O.patch i):ℝ)*(W^2*K^2*D*J+K*J'):=by simp; ring
    _≤_:=mul_le_mul_of_nonneg_right hcard (by positivity)

end XuGap.OriginalActualPhysicalWindowMeanJet432
#print axioms XuGap.OriginalActualPhysicalWindowMeanJet432.actual_mean_curve
#print axioms XuGap.OriginalActualPhysicalWindowMeanJet432.actual_mean_jet_restrict
#print axioms XuGap.OriginalActualPhysicalWindowMeanJet432.actual_mean_jet_price
