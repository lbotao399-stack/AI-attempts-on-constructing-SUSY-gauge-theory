import OriginalActualPhysicalWindowJetPrice432
import OriginalActualResolventExponential851
import Mathlib.Tactic
/-! Literal (10.17) physical Gram floor and exponential row price
give the local inverse entries and the actual selected derivative
covariance price. No independent C' or R entry cap. -/
noncomputable section
open Matrix
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowRootScore432
open OriginalActualPhysicalWindowJet432 OriginalActualPhysicalWindowJetPrice432
open OriginalActualSelectedWeightedCovariance432 OriginalActualHeldScorePrice432
open ActualPhysicalWindowResidual851 ActualPrincipalGramSpectral851
 ActualResolventExponential851 ActualPrincipalPathPower851
variable {G I:Type} [Fintype G] [DecidableEq G] [Fintype I]

def windowInversePrice (m M ρ B:ℝ):ℝ:=
  M⁻¹*splitConstant ρ (1+B/M) ((M-m)/M)

theorem windowInversePrice_nonneg (m M ρ B:ℝ)
    (hm:0<m) (hM:m<M) (hρ:0<ρ) (hB:0≤B):0≤windowInversePrice m M ρ B:=by
  have hMp:0<M:=hm.trans hM
  have hW:1≤1+B/M:=by linarith [div_nonneg hB hMp.le]
  have hlog:0≤Real.log (1+B/M):=Real.log_nonneg hW
  have hq: (M-m)/M<1:=(div_lt_iff₀ hMp).2 (by linarith)
  unfold windowInversePrice splitConstant splitAlpha
  positivity

theorem actual_local_inverse_from_gram (A:Matrix G G ℝ) (O:NativeWindowRoster G)
    (m M ρ B:ℝ) (hm:0<m) (hM:m<M) (hρ:0<ρ) (hB:0≤B)
    (hL:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ) (hz:∀ i,d i i=0) (hd:∀ i j,0≤d i j)
    (ht:∀ i j k,d i j≤d i k+d k j)
    (hr:∀ i,∑ j:G,weightAbs d ρ A i j≤B)
    (i:G) (p q:O.patch i):
    |(actualLocalGram A O 0 i)⁻¹ p q|≤windowInversePrice m M ρ B:=by
  let e:=O.embed i
  let P:=actualWindow A e
  let d':O.patch i→O.patch i→ℝ:=fun p q=>d p.val q.val
  have hp:actualLocalGram A O 0 i=P:=by unfold actualLocalGram P; rw [zero_smul,add_zero]
  obtain ⟨hl,hu⟩:=actualPrincipalBounds A e m M hL hU
  letI:Nonempty (O.patch i):=⟨O.index i⟩
  have hrow:∀ p:O.patch i,∑ q:O.patch i,weightAbs d' ρ P p q≤B:=by
    intro p
    change ∑ q:O.patch i,weightAbs d ρ A p.val q.val≤B
    exact (selected_sum_le e (weightAbs d ρ A p.val) (fun q=>weightAbsNonneg d ρ A p.val q)).trans (hr p.val)
  have hs:=actualResolventUniformExp P m M 0 hm hM (by norm_num) hl hu d' ρ B hρ hB
    (fun p=>hz p.val) (fun p q=>hd p.val q.val) (fun p q k=>ht p.val q.val k.val) hrow p q
  dsimp only at hs
  rw [zero_smul,add_zero,add_zero] at hs
  have hMp:0<M:=hm.trans hM
  have hq':0<(M-m)/M:=div_pos (by linarith) hMp
  have hq'':(M-m)/M<1:=(div_lt_iff₀ hMp).2 (by linarith)
  have hw:1≤1+B/M:=by linarith [div_nonneg hB hMp.le]
  have hσ:=actualSplitRatePositive ρ (1+B/M) ((M-m)/M) hρ hw hq' hq''
  have hex:Real.exp (-splitRate ρ (1+B/M) ((M-m)/M)*d' p q)≤1:=
    Real.exp_le_one_iff.mpr (by nlinarith [hd p.val q.val])
  rw [hp]
  exact hs.trans (mul_le_of_le_one_right (windowInversePrice_nonneg m M ρ B hm hM hρ hB) hex)

theorem actual_selected_covariance_jet_from_physical_root
    (A A':Matrix G G ℝ) (O:NativeWindowRoster G) (e:I↪G)
    (m M ρ B D W R:ℝ) (k:ℕ)
    (hm:0<m) (hM:m<M) (hρ:0<ρ) (hB:0≤B) (hD:0≤D) (hW:0≤W) (hR:0≤R)
    (hL:(A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-A).PosSemidef)
    (d:G→G→ℝ) (hz:∀ i,d i i=0) (hd:∀ i j,0≤d i j)
    (ht:∀ i j k,d i j≤d i k+d k j)
    (hr:∀ i,∑ j:G,weightAbs d ρ A i j≤B)
    (o:G) (hcard:∀ i:I,(Fintype.card (O.patch (e i)):ℝ)≤W)
    (hread:∀ i:I,∀ p:O.patch (e i),d o p.val≤R)
    (hder:∀ i,∑ j:G,|A' i j|≤D*(1+d o i)^k):
    RC ((actualSymCovarianceJet A A' O).submatrix e e)
      ((Fintype.card I:ℝ)*(W^2*(windowInversePrice m M ρ B)^2*(D*(1+R)^k))):=by
  apply actual_selected_covariance_jet_price A A' O e _ _ W
    (windowInversePrice_nonneg m M ρ B hm hM hρ hB) (by positivity) hW hcard
  · intro i p q
    exact actual_local_inverse_from_gram A O m M ρ B hm hM hρ hB hL hU d hz hd ht hr (e i) p q
  · intro i p q
    have he:|A' p.val q.val|≤∑ j:G,|A' p.val j|:=
      Finset.single_le_sum (fun j _=>abs_nonneg (A' p.val j)) (Finset.mem_univ q.val)
    exact he.trans ((hder p.val).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hd o p.val]) (by linarith [hread i p]) k) hD))

end XuGap.OriginalActualPhysicalWindowRootScore432
#print axioms XuGap.OriginalActualPhysicalWindowRootScore432.windowInversePrice_nonneg
#print axioms XuGap.OriginalActualPhysicalWindowRootScore432.actual_local_inverse_from_gram
#print axioms XuGap.OriginalActualPhysicalWindowRootScore432.actual_selected_covariance_jet_from_physical_root
