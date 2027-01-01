import Step05ActualFirstInverseColumnRowColCaps432
import Step05ActualFirstRawMidpointParentBound432

/-! Literal first global original covariance from the actual
selected m,M and exponential row/column bounds, with true
compound metric/physical midpoint windows. All inverse/defect
caps generated from existing native exact resolvent/shell
lemmas, no additional arbitrary cap input. Actual physical
selected weighted A proof and numerical late-delay domain
remain explicit, native source not replayed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualRowColQuadratic851 XuGap.ActualResolventExponential851
open scoped BigOperators Matrix
variable (N M:ℕ+) (L:ℕ)(cutN:Paper.Lattice N)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]

theorem actualFirstWeightAbsMono432 {G:Type}[Fintype G]
    (d:G→G→ℝ)(hd:∀i j,0≤d i j)(a b:ℝ)(hab:a≤b)
    (A:Matrix G G ℝ)(i j:G):
    weightAbs d a A i j≤weightAbs d b A i j:=by
  unfold weightAbs
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (hd i j))) (abs_nonneg _)

/-- Exact actual native first whole covariance receiver. The
true selected Gram source (global physical gap and both weighted
row/col prices) is the only analytic matrix input; actual
window/outside-distance, inverse and defect caps follow. -/
theorem actualFirstGlobalCovarianceFromPhysicalGap432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:100≤r)
    (tree:FineLink N→Bool)(A:Rows (FineCol N) R)(m M0 ρ B y:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)(hy:0<y)
    (hL:(fullSelectedGram (compoundWindows N M L sites cutN r tree ⌊(L:ℝ)*r/5⌋₊) A-
      m•(1:Matrix (FineCol N) (FineCol N) ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix (FineCol N) (FineCol N) ℝ)-
      fullSelectedGram (compoundWindows N M L sites cutN r tree ⌊(L:ℝ)*r/5⌋₊) A).PosSemidef)
    (haR:∀i,∑j,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) ρ
      (fullSelectedGram (compoundWindows N M L sites cutN r tree ⌊(L:ℝ)*r/5⌋₊) A) i j≤B)
    (haC:∀j,∑i,weightAbs (actualFirstCompoundColumnDist432 N M L cutN) ρ
      (fullSelectedGram (compoundWindows N M L sites cutN r tree ⌊(L:ℝ)*r/5⌋₊) A) i j≤B)
    (hSmall:
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualFirstInverseShellCap432 L γ
      let σ:=min (ρ/2) (γ/4)
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0)):
    let w:=compoundWindows N M L sites cutN r tree ⌊(L:ℝ)*r/5⌋₊
    let C:=w.cov A
    let Q:=y⁻¹•C⁻¹
    C.PosDef ∧ Q.PosDef ∧ (y•Q)*C=1:=by
  classical
  let radius:=⌊(L:ℝ)*r/5⌋₊
  let w:=compoundWindows N M L sites cutN r tree radius
  let G:=fullSelectedGram w A
  let O:=compoundFullWindowRoster N radius
  let d:=actualFirstCompoundColumnDist432 N M L cutN
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualFirstInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hd:∀i j,0≤d i j:=fun _ _=>dist_nonneg
  have hρrel:2*σ≤ρ:=by
    have hh:σ≤ρ/2:=min_le_left _ _
    linarith
  have hγrel:2*σ≤γ/2:=by
    have hh:σ≤γ/4:=min_le_right _ _
    linarith
  have hInv:=actualFirstInverseAndOwnWindowCaps432 N M L cutN hLfit hNM
    G O m M0 0 ρ B hm hM (by norm_num) hρ hB hL hU haR
  have hInvR:∀i,∑j,weightAbs d (γ/2) G⁻¹ i j≤K:=by
    simpa [γ,K,d,G,O] using hInv.1.1
  have hInvC:∀j,∑i,weightAbs d (γ/2) G⁻¹ i j≤K:=by
    simpa [γ,K,d,G,O] using hInv.1.2
  have hRtildeR:∀i,∑j,weightAbs d (γ/2) (actualRtilde G O 0) i j≤K:=by
    simpa [γ,K,d,G,O] using hInv.2.1
  have hRtildeC:∀j,∑i,weightAbs d (γ/2) (actualRtilde G O 0) i j≤K:=by
    simpa [γ,K,d,G,O] using hInv.2.2
  have hK:0≤K:=by
    let i:FineCol N:=Classical.choice inferInstance
    exact (Finset.sum_nonneg (fun j _=>weightAbsNonneg d _ _ i j)).trans (hInvR i)
  have hIR:=actualWeightedToRowCol G⁻¹ d (γ/2) K (by linarith) hd hInvR hInvC
  have haR':∀i,∑j,weightAbs d (2*σ) G i j≤B:=fun i=>
    (Finset.sum_le_sum (fun j _=>actualFirstWeightAbsMono432 d hd _ _ hρrel G i j)).trans (haR i)
  have haC':∀j,∑i,weightAbs d (2*σ) G i j≤B:=fun j=>
    (Finset.sum_le_sum (fun i _=>actualFirstWeightAbsMono432 d hd _ _ hρrel G i j)).trans (haC j)
  have hrR':∀i,∑j,weightAbs d (2*σ) (actualRtilde G O 0) i j≤K:=fun i=>
    (Finset.sum_le_sum (fun j _=>actualFirstWeightAbsMono432 d hd _ _ hγrel (actualRtilde G O 0) i j)).trans (hRtildeR i)
  have hrC':∀j,∑i,weightAbs d (2*σ) (actualRtilde G O 0) i j≤K:=fun j=>
    (Finset.sum_le_sum (fun i _=>actualFirstWeightAbsMono432 d hd _ _ hγrel (actualRtilde G O 0) i j)).trans (hRtildeC j)
  have hMargin:=actualFirstCovarianceMidpointExterior432 N M L cutN r hLfit hr
    (actualFirstRawMidpointParentBound432 N M L cutN hLfit hNM)
  have hAll:=actualFirstGlobalCovarianceFromWeighted432 N M L cutN sites r tree radius A
    m M0 K σ (r/25) B K y hm hM hK hσ.le hB hK hy hMargin hL hU
    hIR.1 hIR.2 haR' haC' hrR' hrC' hSmall
  exact ⟨hAll.1,hAll.2.1,hAll.2.2.1⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGlobalCovarianceFromPhysicalGap432
