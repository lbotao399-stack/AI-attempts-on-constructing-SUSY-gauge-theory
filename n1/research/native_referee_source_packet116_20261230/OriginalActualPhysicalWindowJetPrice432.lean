import OriginalActualPhysicalWindowJet432
import Mathlib.Tactic
/-! Polynomial price of the derivative made by the actual physical
fixed-window column. Only real window members and actual selected
centers count, not the full lattice volume or an extra covariance. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowJetPrice432
open OriginalActualPhysicalWindowJet432 ActualPhysicalWindowResidual851
open OriginalActualSelectedWeightedCovariance432 OriginalActualHeldScorePrice432
variable {G I:Type} [Fintype G] [DecidableEq G] [Fintype I]

omit [Fintype G] [DecidableEq G] [Fintype I] in
theorem mul_entry_price {H:Type*} [Fintype H] (A B:Matrix H H ℝ) (a b:ℝ)
    (ha:0≤a) (_hb:0≤b) (hA:∀ i j,|A i j|≤a) (hB:∀ i j,|B i j|≤b) (i j:H):
    |(A*B) i j|≤(Fintype.card H:ℝ)*a*b:=by
  rw [Matrix.mul_apply]
  calc
    _≤∑ k:H,|A i k*B k j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ _k:H,a*b:=Finset.sum_le_sum fun k _=>by
      rw [abs_mul]
      exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ha
    _=_:=by simp; ring

omit [Fintype G] [Fintype I] in
theorem actual_local_jet_entry_price (A A':Matrix G G ℝ) (O:NativeWindowRoster G)
    (u:ℝ) (i:G) (K D W:ℝ) (hK:0≤K) (hD:0≤D) (_hW:0≤W)
    (hcard:(Fintype.card (O.patch i):ℝ)≤W)
    (hR:∀ p q:O.patch i,|(actualLocalGram A O u i)⁻¹ p q|≤K)
    (hA:∀ p q:O.patch i,|A' p.val q.val|≤D) (p q:O.patch i):
    |actualLocalJet A A' O u i p q|≤W^2*K^2*D:=by
  let R:Matrix (O.patch i) (O.patch i) ℝ:=(actualLocalGram A O u i)⁻¹
  let D':Matrix (O.patch i) (O.patch i) ℝ:=A'.submatrix (O.embed i) (O.embed i)
  let n:ℝ:=Fintype.card (O.patch i)
  have hn:0≤n:=by dsimp [n]; positivity
  have hD':∀ p q,|D' p q|≤D:=hA
  have h1:∀ p q,|(R*D') p q|≤n*K*D:=mul_entry_price R D' K D hK hD hR hD'
  have h2:=mul_entry_price (R*D') R (n*K*D) K (by positivity) hK h1 hR p q
  change |(-(R*D'*R)) p q|≤_
  rw [Matrix.neg_apply,abs_neg]
  apply h2.trans
  have hs:n^2≤W^2:=pow_le_pow_left₀ hn hcard 2
  have hm:=mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg K) hD)
  nlinarith only [hm,show n*(n*K*D)*K=n^2*(K^2*D) by ring]

omit [Fintype G] [Fintype I] in
theorem actual_window_column_jet_price (A A':Matrix G G ℝ) (O:NativeWindowRoster G)
    (u:ℝ) (i j:G) (K D W:ℝ) (hK:0≤K) (hD:0≤D) (hW:0≤W)
    (hcard:(Fintype.card (O.patch i):ℝ)≤W)
    (hR:∀ p q:O.patch i,|(actualLocalGram A O u i)⁻¹ p q|≤K)
    (hA:∀ p q:O.patch i,|A' p.val q.val|≤D):
    |actualRtildeJet A A' O u j i|≤W^2*K^2*D:=by
  by_cases hj:j∈O.patch i
  · rw [actualRtildeJet,dif_pos hj]
    exact actual_local_jet_entry_price A A' O u i K D W hK hD hW hcard hR hA ⟨j,hj⟩ (O.index i)
  · rw [actualRtildeJet,dif_neg hj,abs_zero]
    positivity

omit [Fintype G] in
theorem actual_selected_covariance_jet_price (A A':Matrix G G ℝ) (O:NativeWindowRoster G)
    (e:I↪G) (K D W:ℝ) (hK:0≤K) (hD:0≤D) (hW:0≤W)
    (hcard:∀ i:I,(Fintype.card (O.patch (e i)):ℝ)≤W)
    (hR:∀ i:I,∀ p q:O.patch (e i),|(actualLocalGram A O 0 (e i))⁻¹ p q|≤K)
    (hA:∀ i:I,∀ p q:O.patch (e i),|A' p.val q.val|≤D):
    RC ((actualSymCovarianceJet A A' O).submatrix e e)
      ((Fintype.card I:ℝ)*(W^2*K^2*D)):=by
  have hp:∀ i j:I,|actualRtildeJet A A' O 0 (e j) (e i)|≤W^2*K^2*D:=fun i j=>
    actual_window_column_jet_price A A' O 0 (e i) (e j) K D W hK hD hW (hcard i) (hR i) (hA i)
  apply actual_selected_inverse_entry_rc _ _ (by positivity)
  intro i j
  change |(1/2:ℝ)*(actualRtildeJet A A' O 0 (e i) (e j)+actualRtildeJet A A' O 0 (e j) (e i))|≤_
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]
  have hh:|actualRtildeJet A A' O 0 (e i) (e j)+actualRtildeJet A A' O 0 (e j) (e i)|≤
      2*(W^2*K^2*D):=(abs_add_le _ _).trans (by linarith [hp i j,hp j i])
  linarith

end XuGap.OriginalActualPhysicalWindowJetPrice432
#print axioms XuGap.OriginalActualPhysicalWindowJetPrice432.mul_entry_price
#print axioms XuGap.OriginalActualPhysicalWindowJetPrice432.actual_local_jet_entry_price
#print axioms XuGap.OriginalActualPhysicalWindowJetPrice432.actual_window_column_jet_price
#print axioms XuGap.OriginalActualPhysicalWindowJetPrice432.actual_selected_covariance_jet_price
