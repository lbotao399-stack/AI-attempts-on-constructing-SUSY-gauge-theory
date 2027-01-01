import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeRatioResidualWeightedCap432

/-! Exact ORIGINAL OLD native full covariance from actual selected
physical gap and weighted row capacities. Same B7 active windows,
U13 true full physical own-window roster, no independent inverse,
no hard2 geometry. Original active compression is after full Gram
with every boundary row retained. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPrincipalPathPower851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualSelectedCovarianceDerived851 XuGap.ActualRowColQuadratic851
  XuGap.ActualResolventExponential851
open scoped BigOperators Matrix
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeRatioResidualWeightedFromPhysicalGap432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hU:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (hSmall:
      let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
      let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
      let σ:=min (ρ/2) (γ/4)
      K*(Real.exp (-σ*(r/25))*(B*K))≤1/(2*M0)):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let ε:=Real.exp (-σ*(r/25))*(B*K)
    actualOldNativeWeightBoth432 d σ (G*actualSymCovariance G O-1) (B*(K*ε)):=by
  classical
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let K:=M0⁻¹*splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let ε:=Real.exp (-σ*(r/25))*(B*K)
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hd:∀i j,d i j≥0:=fun _ _=>dist_nonneg
  have htri:∀i j k,d i j≤d i k+d k j:=fun _ _ _=>dist_triangle _ _ _
  have hρrel:2*σ≤ρ:=by
    have hh:σ≤ρ/2:=min_le_left _ _
    linarith
  have hγrel:2*σ≤γ/2:=by
    have hh:σ≤γ/4:=min_le_right _ _
    linarith
  have hInv:=actualOldNativeInverseAndOwnWindowCaps432 N M L hLfit hNM
    G O m M0 0 ρ B hm hM (by norm_num) hρ hB hL hU haR
  have hInvR:∀i,∑j,weightAbs d (γ/2) G⁻¹ i j≤K:=by simpa [γ,K,G,O] using hInv.1.1
  have hInvC:∀j,∑i,weightAbs d (γ/2) G⁻¹ i j≤K:=by simpa [γ,K,G,O] using hInv.1.2
  have hRtildeR:∀i,∑j,weightAbs d (γ/2) (actualRtilde G O 0) i j≤K:=by
    simpa [γ,K,G,O] using hInv.2.1
  have hRtildeC:∀j,∑i,weightAbs d (γ/2) (actualRtilde G O 0) i j≤K:=by
    simpa [γ,K,G,O] using hInv.2.2
  have hK:0≤K:=by
    let i:Col:=Classical.choice inferInstance
    exact (Finset.sum_nonneg (fun j _=>weightAbsNonneg d _ _ i j)).trans (hInvR i)
  have hmono (a b:ℝ)(hab:a≤b)(H:Matrix Col Col ℝ)(i j:Col):
      weightAbs d a H i j≤weightAbs d b H i j:=by
    unfold weightAbs
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (hd i j))) (abs_nonneg _)
  have hIR:=actualWeightedToRowCol G⁻¹ d (γ/2) K (by linarith) hd hInvR hInvC
  have haR':∀i,∑j,weightAbs d (2*σ) G i j≤B:=fun i=>
    (Finset.sum_le_sum (fun j _=>hmono _ _ hρrel G i j)).trans (haR i)
  have haC':∀j,∑i,weightAbs d (2*σ) G i j≤B:=fun j=>
    (Finset.sum_le_sum (fun i _=>hmono _ _ hρrel G i j)).trans (haC j)
  have hrR':∀i,∑j,weightAbs d (2*σ) (actualRtilde G O 0) i j≤K:=fun i=>
    (Finset.sum_le_sum (fun j _=>hmono _ _ hγrel (actualRtilde G O 0) i j)).trans (hRtildeR i)
  have hrC':∀j,∑i,weightAbs d (2*σ) (actualRtilde G O 0) i j≤K:=fun j=>
    (Finset.sum_le_sum (fun i _=>hmono _ _ hγrel (actualRtilde G O 0) i j)).trans (hRtildeC j)
  have hMargin:∀ i j : Col, j ∉ O.patch i → r / 25 ≤ d j i:=by
    intro i j hj
    change j∉actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) i.1 at hj
    have h:=actualOldNativeOwnWindowExterior432 N M L hLfit hNM r hr i j hj
    change r / 25 < dist _ _ at h
    change r / 25 ≤ dist _ _
    rw [dist_comm]
    exact h.le
  have hG:G.PosDef:=actualPositiveFromFloor G m hm hL
  have hdef:=actualWeightedResidualRowCol G hG O 0 (by norm_num)
    d σ (r/25) B K hσ.le hB hK htri hMargin (by simpa using haR') (by simpa using haC') hrR' hrC'
  have hdefRC:=actualWeightedToRowCol (actualDefect G O 0) d σ ε hσ.le hd hdef.1 hdef.2
  have haσ:actualOldNativeWeightBoth432 d σ G B:=⟨
    fun i=>(Finset.sum_le_sum (fun j _=>hmono σ (2*σ) (by linarith) G i j)).trans (haR' i),
    fun j=>(Finset.sum_le_sum (fun i _=>hmono σ (2*σ) (by linarith) G i j)).trans (haC' j)⟩
  have hiσ:actualOldNativeWeightBoth432 d σ G⁻¹ K:=⟨
    fun i=>(Finset.sum_le_sum (fun j _=>hmono σ (γ/2) (by linarith) G⁻¹ i j)).trans (hInvR i),
    fun j=>(Finset.sum_le_sum (fun i _=>hmono σ (γ/2) (by linarith) G⁻¹ i j)).trans (hInvC j)⟩
  exact actualOldNativeRatioResidualWeightedCap432 G O hG d σ hσ.le
    (fun i j=>dist_comm _ _) htri B K ε hB hK (by dsimp [ε];positivity) haσ hiσ hdef
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioResidualWeightedFromPhysicalGap432
