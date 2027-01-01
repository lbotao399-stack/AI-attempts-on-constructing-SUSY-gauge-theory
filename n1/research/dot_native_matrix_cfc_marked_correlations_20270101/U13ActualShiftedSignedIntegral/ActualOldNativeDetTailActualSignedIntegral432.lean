import ActualOldNativeDetShiftedSignedIntegral432
import ActualOldNativeDetWeightedRowNorm432
import ActualOldNativeInverseAndOwnWindowCapsUnified432
import ActualOldNativeMidpointParentBoundUnified432
import ActualOldReversePhysicalAllWindowsUnified432
import ActualOldNativeSelectedCovarianceUnified432
import ActualOldNativeDetTailWeightedFromPhysicalGap432
import ActualOldNativeDetTailOrderedIntegralPrice432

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
open MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.Operator
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "d"=>actualOldNativeColumnDist432 N M L
variable {Seed R:Type}[Fintype Seed][Fintype R]
local instance (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool) :
    DecidableEq (ActualOldOrdinaryActiveCol432 N M L sites r tree) := Classical.decEq _

theorem actualOldNativeDetTailActualSignedIntegral432
    (hLfit:0<L)(hNM:N.val=L*M.val)
    (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(hr:200≤r)
    (tree:Link N.val→Bool)(A:Rows Col R)(m M0 ρ B:ℝ)
    (hm:0<m)(hM:m<M0)(hρ:0<ρ)(hB:0≤B)
    (hL:(fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A-
      m•(1:Matrix Col Col ℝ)).PosSemidef)
    (hUorig:(M0•(1:Matrix Col Col ℝ)-
      fullSelectedGram (actualOldOrdinaryNativeWindows432 N M L sites r tree) A).PosSemidef)
    (haR:∀i,∑j,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)
    (haC:∀j,∑i,weightAbs d ρ (fullSelectedGram
      (actualOldOrdinaryNativeWindows432 N M L sites r tree) A) i j≤B)

    (i:Col):
    let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
    let G:=fullSelectedGram w A
    let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
    let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
    let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
    let σ:=min (ρ/2) (γ/4)
    let KE:=Real.exp (-σ*(r/25))*B*KR
    KE/M0<1 →
    (∑'k:ℕ,∫u in Set.Ioi (0:ℝ),(-1:ℝ)^(k+1)*(actualRtilde G O u*(actualDefect G O u)^(k+1)) i i)=
    ∫u in Set.Ioi (0:ℝ),((G+u•(1:Matrix Col Col ℝ))⁻¹-actualRtilde G O u) i i:=by
  classical
  let w:=actualOldOrdinaryNativeWindows432 N M L sites r tree
  let G:=fullSelectedGram w A
  let O:=actualOldReversePhysicalAllWindows432 (N:=N) L r
  let γ:=splitRate ρ (1+B/M0) ((M0-m)/M0)
  let KR:=splitConstant ρ (1+B/M0) ((M0-m)/M0)*actualOldNativeInverseShellCap432 L γ
  let σ:=min (ρ/2) (γ/4)
  let KE:=Real.exp (-σ*(r/25))*B*KR
  have hMp:=hm.trans hM
  have hW:1≤1+B/M0:=by linarith [div_nonneg hB hMp.le]
  have hq:0<(M0-m)/M0:=div_pos (by linarith) hMp
  have hql:(M0-m)/M0<1:=(div_lt_iff₀ hMp).mpr (by linarith)
  have hγ:0<γ:=actualSplitRatePositive _ _ _ hρ hW hq hql
  have hKR:0≤KR:=by
    let i0:Col:=Classical.choice (inferInstance:Nonempty Col)
    have h0:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 0 ρ B hm hM (by norm_num) hρ hB hL hUorig haR haC
    have hh:0≤M0⁻¹*KR:=by
      have hh0:0≤∑j:Col,weightAbs d σ (actualRtilde G O 0) i0 j:=
        Finset.sum_nonneg (fun j _=>weightAbsNonneg d σ _ i0 j)
      have hh1:=hh0.trans (h0.1.1 i0)
      simpa [KR,γ,mul_assoc] using hh1
    exact nonneg_of_mul_nonneg_right hh (inv_pos.mpr hMp)
  have hKE:0≤KE:=by dsimp [KE];positivity
  dsimp only
  intro hSmall
  have hσ:0<σ:=lt_min (by linarith) (by linarith)
  have hU:∀u:ℝ,0≤u→IsUnit ((G+u•(1:Matrix Col Col ℝ)).det):=by
    intro u hu
    exact (Matrix.isUnit_iff_isUnit_det _).mp (actualOldNativePositiveFloorPosDef432 _ (m+u)
      (by linarith) (actualOldNativeShiftedFloor432 G m u hL)).isUnit
  have hRn:∀u:ℝ,0≤u→‖actualRtilde G O u‖≤KR/(M0+u):=by
    intro u hu
    have h:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 u ρ B hm hM hu hρ hB hL hUorig haR haC
    have hR:=actualOldNativeDetWeightedRowNorm432 (actualRtilde G O u) d σ _ hσ.le ((Finset.sum_nonneg (fun j _=>weightAbsNonneg d σ (actualRtilde G O u) i j)).trans (h.1.1 i)) (fun _ _=>dist_nonneg) h.1.1
    refine hR.trans_eq ?_
    dsimp [KR,γ]
    rw [div_eq_mul_inv]
    ring
  have hEn:∀u:ℝ,0≤u→‖actualDefect G O u‖≤KE/(M0+u):=by
    intro u hu
    have h:=actualOldNativeDetTailWeightedFromPhysicalGap432 N M L hLfit hNM sites r hr tree A m M0 u ρ B hm hM hu hρ hB hL hUorig haR haC
    have hE:=actualOldNativeDetWeightedRowNorm432 (actualDefect G O u) d σ _ hσ.le ((Finset.sum_nonneg (fun j _=>weightAbsNonneg d σ (actualDefect G O u) i j)).trans (h.2.1 i)) (fun _ _=>dist_nonneg) h.2.1
    refine hE.trans_eq ?_
    dsimp [KE,KR,γ,σ]
    rw [div_eq_mul_inv]
    ring
  have hC:∀k:ℕ,ContinuousOn (fun u:ℝ=>(actualRtilde G O u*(actualDefect G O u)^(k+1)) i i) (Ici 0):=by
    intro k
    simp_rw [←actualFirstWindowResolventWord_sum432]
    apply continuousOn_finsetSum
    intro x hx
    apply continuousOn_finsetSum
    intro w hw
    exact actualOldNativeDetWindowWordContinuous432 G O m hm hL i x k w
  exact actualOldNativeDetShiftedSignedIntegral432 G (actualRtilde G O) M0 KR KE hMp hKR hKE hSmall hU hRn hEn i i hC
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailActualSignedIntegral432
