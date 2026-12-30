import OriginalActualPhysicalGramJet432
import OriginalActualPhysicalWindowMeanJet432
import OriginalActualFullGramWeighted851
import Mathlib.Tactic
/-! Exact source chain on the native Rows/Windows from the same
selected physical component: full Gram, affine source, local
principal inverse, selected covariance and actual mean. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualSelectedRowsScoreJets432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851 ActualPrincipalPathPower851
 ActualSelectedWindowMean851 ActualFullGramWeighted851
open OriginalActualPhysicalGramJet432 OriginalActualPhysicalWindowJet432
 OriginalActualPhysicalWindowMeanJet432 OriginalActualPhysicalWindowRootScore432
 OriginalActualPhysicalWindowJetPrice432 OriginalActualHeldScorePrice432
variable {I G R:Type} [Fintype G] [DecidableEq G] [Fintype R] [Fintype I]

omit [Fintype G] [Fintype I] in
theorem actual_selected_covariance_rows_curve (w:Windows I G) (rows:ℝ→Rows G R)
    (D:Rows G R) (O:NativeWindowRoster G) (hO:∀ i:I,O.patch (w.loc i)=w.patch i) (s:ℝ)
    (hL:∀ r x,HasDerivAt (fun t=>(rows t).L r x) (D.L r x) s)
    (hpos:∀ᶠ t in 𝓝 s,(fullSelectedGram w (rows t)).PosDef) (i j:I):
    HasDerivAt (fun t=>w.cov (rows t) i j)
      (actualSymCovarianceJet (fullSelectedGram w (rows s)) (fullGramJet w (rows s) D) O
        (w.loc i) (w.loc j)) s:=by
  have h:=actual_window_covariance_curve (fun t=>fullSelectedGram w (rows t))
    (fullGramJet w (rows s) D) O s
    (actual_fullGram_curve w rows D s hL) hpos (w.loc i) (w.loc j)
  convert h using 1
  ext t
  rw [actualSelectedCovSubmatrix w (rows t) O hO]
  rfl

omit [Fintype I] in
theorem actual_selected_mean_rows_curve (w:Windows I G) (rows:ℝ→Rows G R)
    (D:Rows G R) (O:NativeWindowRoster G) (hO:∀ i:I,O.patch (w.loc i)=w.patch i) (s:ℝ)
    (hL:∀ r x,HasDerivAt (fun t=>(rows t).L r x) (D.L r x) s)
    (hf:∀ r,HasDerivAt (fun t=>(rows t).f r) (D.f r) s)
    (hpos:∀ᶠ t in 𝓝 s,(fullSelectedGram w (rows t)).PosDef) (i:I):
    HasDerivAt (fun t=>w.mean (rows t) i)
      (actualMeanJet (fullSelectedGram w (rows s)) (fullGramJet w (rows s) D) O
        (fullSelectedSource w (rows s)) (fullSourceJet w (rows s) D) (w.loc i)) s:=by
  have h:=actual_mean_curve (fun t=>fullSelectedGram w (rows t))
    (fullGramJet w (rows s) D) (fun t=>fullSelectedSource w (rows t))
    (fullSourceJet w (rows s) D) O s
    (actual_fullGram_curve w rows D s hL) (actual_fullSource_curve w rows D s hL hf) hpos (w.loc i)
  convert h using 1
  ext t
  exact actualOriginalSelectedMean w (rows t) O hO i

omit [Fintype G] [Fintype I] in
theorem actual_source_incident_price (w:Windows I G) (A:Rows G R) (x:G)
    (L₀ F₀:ℝ) (hF₀:0≤F₀)
    (hL:∑ r:R,|w.coeff A r x|≤L₀)
    (hF:∀ r,w.coeff A r x≠0→|A.f r|≤F₀):
    |fullSelectedSource w A x|≤L₀*F₀:=by
  unfold fullSelectedSource
  calc
    _≤∑ r:R,|w.coeff A r x*A.f r|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑ r:R,|w.coeff A r x| * F₀:=by
      apply Finset.sum_le_sum
      intro r _
      by_cases h:w.coeff A r x=0
      · simp [h]
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hF r h) (abs_nonneg _)
    _=_:=by rw [←Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right hL hF₀

theorem actual_selected_rows_cov_mean_price (w:Windows I G) (A D:Rows G R)
    (O:NativeWindowRoster G) (m M ρ Br Bc W L₀ L₁ F₀ F₁:ℝ)
    (hm:0<m) (hM:m<M) (hρ:0<ρ) (hBr:0≤Br) (hBc:0≤Bc)
    (hW:0≤W) (hL₀:0≤L₀) (hL₁:0≤L₁) (hF₀:0≤F₀) (hF₁:0≤F₁)
    (hL:(fullSelectedGram w A-m•(1:Matrix G G ℝ)).PosSemidef)
    (hU:(M•(1:Matrix G G ℝ)-fullSelectedGram w A).PosSemidef)
    (a:R→G) (d:G→G→ℝ) (hz:∀ x,d x x=0) (hd:∀ x y,0≤d x y)
    (ht:∀ x y z,d x y≤d x z+d z y)
    (hrowtri:∀ x y r,d x y≤d (a r) x+d (a r) y)
    (hr:∀ r,∑ x:G,nativeRowPath w A a d ρ r x≤Br)
    (hc:∀ x,∑ r:R,nativeRowPath w A a d ρ r x≤Bc)
    (hcard:∀ i:I,(Fintype.card (O.patch (w.loc i)):ℝ)≤W)
    (hAc:∀ i:I,∀ p:O.patch (w.loc i),∑ r:R,|w.coeff A r p.val|≤L₀)
    (hDc:∀ i:I,∀ p:O.patch (w.loc i),∑ r:R,|w.coeff D r p.val|≤L₁)
    (hf:∀ i:I,∀ p:O.patch (w.loc i),∀ r,
       (w.coeff A r p.val≠0∨w.coeff D r p.val≠0)→|A.f r|≤F₀)
    (hdf:∀ i:I,∀ p:O.patch (w.loc i),∀ r,w.coeff A r p.val≠0→|D.f r|≤F₁):
    let K:=windowInversePrice m M ρ (1+Bc*Br)
    let D₀:=2*L₀*L₁
    let J₀:=L₀*F₀
    let J₁:=L₁*F₀+L₀*F₁
    RC ((actualSymCovarianceJet (fullSelectedGram w A) (fullGramJet w A D) O).submatrix w.loc w.loc)
       ((Fintype.card I:ℝ)*(W^2*K^2*D₀)) ∧
      ∀ i:I,|actualMeanJet (fullSelectedGram w A) (fullGramJet w A D) O
       (fullSelectedSource w A) (fullSourceJet w A D) (w.loc i)|≤
         W*(W^2*K^2*D₀*J₀+K*J₁):=by
  dsimp only
  let B:=1+Bc*Br
  let K:=windowInversePrice m M ρ B
  have hB:0≤B:=by dsimp [B]; positivity
  have hK:=windowInversePrice_nonneg m M ρ B hm hM hρ hB
  have hrows:∀ x,∑ y:G,weightAbs d ρ (fullSelectedGram w A) x y≤B:=fun x=>
    actualFullGramWeightedRows w A a d ρ Br Bc hρ.le hz hrowtri hBr hr hc x
  have hInv:∀ i:I,∀ p q:O.patch (w.loc i),|(actualLocalGram (fullSelectedGram w A) O 0 (w.loc i))⁻¹ p q|≤K:=
    fun i p q=>actual_local_inverse_from_gram _ O m M ρ B hm hM hρ hB hL hU d hz hd ht hrows (w.loc i) p q
  have hder:∀ i:I,∀ p q:O.patch (w.loc i),|fullGramJet w A D p.val q.val|≤2*L₀*L₁:=
    fun i p q=>actual_fullGram_jet_entry_price w A D p.val q.val L₀ L₁ hL₀ hL₁
      (hAc i p) (hAc i q) (hDc i p) (hDc i q)
  refine ⟨actual_selected_covariance_jet_price _ _ O w.loc K _ W hK (by positivity) hW hcard hInv hder,?_⟩
  intro i
  apply actual_mean_jet_price _ _ O _ _ (w.loc i) K _ W _ _ hK (by positivity)
    hW (by positivity) (by positivity) (hcard i) (hInv i) (hder i)
  · intro p hp
    exact actual_source_incident_price w A p L₀ F₀ hF₀ (hAc i ⟨p,hp⟩)
      (fun r h=>hf i ⟨p,hp⟩ r (Or.inl h))
  · intro p hp
    exact actual_fullSource_jet_incident_price w A D p L₀ L₁ F₀ F₁ hL₀ hL₁ hF₀ hF₁
      (hAc i ⟨p,hp⟩) (hDc i ⟨p,hp⟩)
      (fun r h=>hf i ⟨p,hp⟩ r (Or.inr h)) (hdf i ⟨p,hp⟩)

end XuGap.OriginalActualSelectedRowsScoreJets432
#print axioms XuGap.OriginalActualSelectedRowsScoreJets432.actual_selected_covariance_rows_curve
#print axioms XuGap.OriginalActualSelectedRowsScoreJets432.actual_selected_mean_rows_curve
#print axioms XuGap.OriginalActualSelectedRowsScoreJets432.actual_source_incident_price
#print axioms XuGap.OriginalActualSelectedRowsScoreJets432.actual_selected_rows_cov_mean_price
